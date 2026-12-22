select ps_partkey, count(*) from partsupp group by ps_partkey having count(*) > 3
