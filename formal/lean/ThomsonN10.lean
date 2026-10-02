import ThomsonN10.Solution

/-!
# Root module

`lake build` builds this module and thereby `ThomsonN10/Solution.lean`, which will prove

* `ThomsonN10.thomson_ten_M0`
* `ThomsonN10.thomson_ten_M1`
* `ThomsonN10.thomson_ten`
* `ThomsonN10.thomson_ten_unique`

for the statements fixed in `ComparatorChallenges/ThomsonN10.lean`. See `README.md`.

At the foundation stage `ThomsonN10/Solution.lean` is a placeholder, so building this module only
pulls in Mathlib; the four theorems exist (as `sorry`) only in the challenge file.
-/
