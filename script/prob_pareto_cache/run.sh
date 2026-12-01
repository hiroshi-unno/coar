for file in $(ls ./benchmarks/QFL/bounds/pareto_caching/lower_bound/*.qhes ./benchmarks/QFL/bounds/pareto_caching/from_pgcl/lower_bound_*.qhes); do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_pc_polyqent_deg2.json -p qfl $file;
done

for file in $(ls ./benchmarks/QFL/bounds/pareto_caching/upper_bound/*.qhes ./benchmarks/QFL/bounds/pareto_caching/from_pgcl/upper_bound_*.qhes); do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_pc_polyqent_deg1.json -p qfl $file;
done
