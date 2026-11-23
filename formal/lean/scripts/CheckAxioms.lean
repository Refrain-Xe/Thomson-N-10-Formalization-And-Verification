import ThomsonN10.Solution
/-! Axiom check for all four proved challenge theorems (`thomson_ten_M0`, `thomson_ten_M1`,
    `thomson_ten`, `thomson_ten_unique`), the strengthened joint theorem `thomson_ten_main`,
    and the ported admissibility lemmas (`gyroSqDip_injective`, `gyroSqDip_mem`).
    Every declaration must depend only on `propext`, `Classical.choice` and `Quot.sound`
    (in particular no `sorryAx`, `ofReduceBool`, `ofReduceNat` or `trustCompiler`). -/
#print axioms ThomsonN10.thomson_ten_M0
#print axioms ThomsonN10.thomson_ten_M1
#print axioms ThomsonN10.thomson_ten
#print axioms ThomsonN10.thomson_ten_unique
#print axioms ThomsonN10.thomson_ten_main
#print axioms ThomsonN10.gyroSqDip_injective
#print axioms ThomsonN10.gyroSqDip_mem
#check @ThomsonN10.thomson_ten_M0
#check @ThomsonN10.thomson_ten_M1
#check @ThomsonN10.thomson_ten
#check @ThomsonN10.thomson_ten_unique
#check @ThomsonN10.thomson_ten_main
