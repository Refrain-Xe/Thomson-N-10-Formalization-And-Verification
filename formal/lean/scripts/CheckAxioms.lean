import ComparatorChallenges.ThomsonN10
/-! Axiom check for the proved declarations. Foundation stage: the four challenge theorems are
    `sorry`, so what is checked are the ported admissibility lemmas, which must depend only on
    `propext`, `Classical.choice`, `Quot.sound` (in particular no `sorryAx`). Once
    ThomsonN10/Solution.lean proves the four theorems, import that module instead and print
    `ThomsonN10.thomson_ten_M0`, `ThomsonN10.thomson_ten_M1`, `ThomsonN10.thomson_ten` and
    `ThomsonN10.thomson_ten_unique`, as the N=7 repository does for its two theorems. -/
#print axioms ThomsonN10.gyroSqDip_injective
#print axioms ThomsonN10.gyroSqDip_mem
#check @ThomsonN10.gyroSqDip_injective
#check @ThomsonN10.gyroSqDip_mem
