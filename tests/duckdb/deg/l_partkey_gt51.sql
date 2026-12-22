select l_partkey, count(*) from lineitem group by l_partkey having count(*) > 51
