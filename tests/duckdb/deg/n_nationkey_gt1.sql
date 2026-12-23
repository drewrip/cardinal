select n_nationkey, count(*) from nation group by n_nationkey having count(*) > 1
