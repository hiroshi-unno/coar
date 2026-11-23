for file in $(ls ./benchmarks/QHFL/temporal_safety/*.ml); do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/rcaml.json -p ml $file;
done

for file in $(ls ./benchmarks/QHFL/partial_expected_reward/*.ml); do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/rcaml.json -p ml $file;
done
