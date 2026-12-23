select o_orderkey, l_linenumber from orders join lineitem on o_orderkey = l_orderkey where o_totalprice > 400000 and l_quantity < 24
