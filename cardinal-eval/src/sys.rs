//! What the evaluations ask of the OS: memory in use, the machine's CPU
//! and memory, pinning a timing thread, and returning freed heap. Linux
//! reads `/proc`; macOS asks `proc_pidinfo`, `getrusage` and `sysctl`.

/// The process's resident memory in bytes, or 0 if unknown.
pub fn rss() -> u64 {
    imp::rss()
}

/// The process's peak resident memory in bytes, or 0 if unknown.
pub fn peak_rss() -> u64 {
    imp::peak_rss()
}

/// The machine's memory in bytes.
pub fn memory_bytes() -> Option<u64> {
    imp::memory_bytes()
}

/// The CPU's model name.
pub fn cpu_model() -> Option<String> {
    imp::cpu_model()
}

/// Physical cores (not SMT siblings).
pub fn cores() -> Option<usize> {
    imp::cores()
}

/// Keeps the calling thread on one fast core, for exclusive timing: on
/// Linux pinned to the last core; macOS cannot pin, so the thread asks
/// for the highest QoS class, which keeps it on performance cores.
pub fn pin_timing_thread() {
    imp::pin_timing_thread()
}

/// Returns freed heap memory to the OS, so [`rss`] reads what is in use.
pub fn trim_heap() {
    imp::trim_heap()
}

#[cfg(target_os = "linux")]
mod imp {
    use std::collections::BTreeSet;

    pub fn rss() -> u64 {
        let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
        let pages: u64 = statm.split_whitespace().nth(1).and_then(|p| p.parse().ok()).unwrap_or(0);
        // SAFETY: sysconf only reads a constant.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as u64;
        pages * page
    }

    pub fn peak_rss() -> u64 {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        status
            .lines()
            .find(|l| l.starts_with("VmHWM:"))
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|kb| kb.parse::<u64>().ok())
            .map_or(0, |kb| kb * 1024)
    }

    pub fn memory_bytes() -> Option<u64> {
        let info = std::fs::read_to_string("/proc/meminfo").ok()?;
        let kb: u64 = info.lines().find(|l| l.starts_with("MemTotal:"))?.split_whitespace().nth(1)?.parse().ok()?;
        Some(kb * 1024)
    }

    fn cpuinfo() -> String {
        std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default()
    }

    fn field(block: &str, name: &str) -> Option<String> {
        block.lines().find(|l| l.starts_with(name)).and_then(|l| l.split(':').nth(1)).map(|v| v.trim().to_string())
    }

    pub fn cpu_model() -> Option<String> {
        field(&cpuinfo(), "model name")
    }

    pub fn cores() -> Option<usize> {
        let physical: BTreeSet<(String, String)> =
            cpuinfo().split("\n\n").filter_map(|b| Some((field(b, "physical id")?, field(b, "core id")?))).collect();
        (!physical.is_empty()).then_some(physical.len())
    }

    pub fn pin_timing_thread() {
        let n = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        // SAFETY: a zeroed cpu_set_t is a valid empty set; the call only reads it.
        unsafe {
            let mut set: libc::cpu_set_t = std::mem::zeroed();
            libc::CPU_SET(n - 1, &mut set);
            libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set);
        }
    }

    pub fn trim_heap() {
        // SAFETY: malloc_trim only releases free heap memory.
        unsafe { libc::malloc_trim(0) };
    }
}

#[cfg(target_os = "macos")]
mod imp {
    use std::ffi::{CStr, c_void};

    pub fn rss() -> u64 {
        // SAFETY: proc_pidinfo writes at most `size` bytes into `info`.
        unsafe {
            let mut info: libc::proc_taskinfo = std::mem::zeroed();
            let size = std::mem::size_of::<libc::proc_taskinfo>() as libc::c_int;
            let n = libc::proc_pidinfo(libc::getpid(), libc::PROC_PIDTASKINFO, 0, (&raw mut info).cast(), size);
            if n == size { info.pti_resident_size } else { 0 }
        }
    }

    pub fn peak_rss() -> u64 {
        // SAFETY: getrusage fills the zeroed struct it is given.
        unsafe {
            let mut usage: libc::rusage = std::mem::zeroed();
            if libc::getrusage(libc::RUSAGE_SELF, &mut usage) != 0 {
                return 0;
            }
            // In bytes on macOS (kilobytes on Linux).
            usage.ru_maxrss as u64
        }
    }

    /// A sysctl's raw value, read into `T`.
    fn sysctl<T: Copy>(name: &CStr) -> Option<T> {
        // SAFETY: sysctlbyname writes at most `len` bytes into `value`.
        unsafe {
            let mut value: T = std::mem::zeroed();
            let mut len = std::mem::size_of::<T>();
            let ok = libc::sysctlbyname(name.as_ptr(), (&raw mut value).cast(), &mut len, std::ptr::null_mut(), 0) == 0;
            (ok && len == std::mem::size_of::<T>()).then_some(value)
        }
    }

    pub fn memory_bytes() -> Option<u64> {
        sysctl::<u64>(c"hw.memsize")
    }

    pub fn cpu_model() -> Option<String> {
        let mut buf = [0u8; 256];
        let mut len = buf.len();
        // SAFETY: sysctlbyname writes at most `len` bytes into `buf`.
        let ok = unsafe {
            libc::sysctlbyname(c"machdep.cpu.brand_string".as_ptr(), buf.as_mut_ptr().cast(), &mut len, std::ptr::null_mut(), 0)
        } == 0;
        ok.then(|| CStr::from_bytes_until_nul(&buf[..len]).ok().map(|s| s.to_string_lossy().trim().to_string()))?
    }

    pub fn cores() -> Option<usize> {
        sysctl::<i32>(c"hw.physicalcpu").filter(|&n| n > 0).map(|n| n as usize)
    }

    pub fn pin_timing_thread() {
        // SAFETY: sets only the calling thread's QoS class.
        unsafe { libc::pthread_set_qos_class_self_np(libc::qos_class_t::QOS_CLASS_USER_INTERACTIVE, 0) };
    }

    unsafe extern "C" {
        fn malloc_zone_pressure_relief(zone: *mut c_void, goal: usize) -> usize;
    }

    pub fn trim_heap() {
        // SAFETY: a null zone and goal 0 release free memory from every zone.
        unsafe { malloc_zone_pressure_relief(std::ptr::null_mut(), 0) };
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
mod imp {
    pub fn rss() -> u64 {
        0
    }
    pub fn peak_rss() -> u64 {
        0
    }
    pub fn memory_bytes() -> Option<u64> {
        None
    }
    pub fn cpu_model() -> Option<String> {
        None
    }
    pub fn cores() -> Option<usize> {
        None
    }
    pub fn pin_timing_thread() {}
    pub fn trim_heap() {}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_machine() {
        assert!(rss() > 0 && peak_rss() > 0);
        assert!(memory_bytes().unwrap() > 0);
        pin_timing_thread();
        trim_heap();
    }
}
