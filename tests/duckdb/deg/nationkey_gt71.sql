select c_nationkey, count(*) from customer group by c_nationkey having count(*) > 71
