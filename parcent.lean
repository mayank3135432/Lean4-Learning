import Mathlib

noncomputable def percenta (x y : ℝ) : ℝ := (x * y) / 100

theorem hpercenta (x y : ℝ) : percenta x y = percenta y x := by
    unfold percenta
    rw [mul_comm x y]

--#eval percenta 2 10
