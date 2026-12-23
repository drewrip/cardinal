select p_partkey, j.ps_suppkey from part join (select l_partkey, ps_suppkey from lineitem join partsupp on l_partkey = ps_partkey) j on p_partkey = j.l_partkey where p_retailprice < 910
