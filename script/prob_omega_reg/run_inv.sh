pldi26_benchmarks=(
    "./benchmarks/QFL/omega_regular/pldi2026/ex3_8.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/ex4_11.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/ex3_9.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/ex3_9_rw.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/null_recurrence.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/EvenOrNegative.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/PersistRW.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/RecurRW.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/GuaranteeRW.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/SafeRWalk1.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/SafeRWalk2.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/Temperature1.qhes"
    "./benchmarks/QFL/omega_regular/pldi2026/Temperature2.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/Temperature3.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/Temperature4.qhes"
    "./benchmarks/QFL/omega_regular/cav2024/FinMemoryControl.qhes"
)

echo
echo "=============== LexPMSM ===============";
for file in "${pldi26_benchmarks[@]}"; do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_omega_lexpmsm_polyqent_deg1.json -p qfl $file;
done

echo
echo "=============== LexGSSM ===============";
for file in "${pldi26_benchmarks[@]}"; do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_omega_lexgssm_polyqent_deg1.json -p qfl $file;
done

echo
echo "=============== PMSM ===============";
for file in "${pldi26_benchmarks[@]}"; do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_omega_pmsm_polyqent_deg1.json -p qfl $file;
done

echo
echo "=============== GSSM ===============";
for file in "${pldi26_benchmarks[@]}"; do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_omega_gssm_polyqent_deg1.json -p qfl $file;
done

echo
echo "=============== SSM ===============";
for file in "${pldi26_benchmarks[@]}"; do
    echo "";
    echo $file;
    time timeout 180 ./_build/default/main.exe -c ./config/solver/muval_qfl_omega_ssm_polyqent_deg1.json -p qfl $file;
done
