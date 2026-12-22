select o_custkey from orders where o_orderdate < date '1998-08-01' group by o_custkey
