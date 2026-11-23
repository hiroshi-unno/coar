for file in $(ls ./benchmarks/QFL/bounds/distribution_bounds/*.qhes); do
    echo "";
    echo $file;
    time timeout 100 ./_build/default/main.exe -c ./config/solver/muval_qfl_polyqent_optimathsat_deg1.json -p qfl $file;
done
