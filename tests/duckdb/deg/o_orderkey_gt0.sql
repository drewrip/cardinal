select o_orderkey, count(*) from orders group by o_orderkey having count(*) > 0
