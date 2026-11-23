for file in $(ls ./benchmarks/OCaml/temporal/oopsla24/*.ml); do
    echo "";
    echo $file;
    time ./_build/default/main.exe -c ./config/solver/effcaml.json -p ml $file;
done