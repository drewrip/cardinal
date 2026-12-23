select l_orderkey, ps_suppkey from lineitem join partsupp on l_partkey = ps_partkey where l_extendedprice < 10147
