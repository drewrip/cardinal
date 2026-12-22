select l_orderkey, count(*) from lineitem group by l_orderkey having count(*) > 7
