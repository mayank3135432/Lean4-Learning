import Mathlib.Data.Real.Basic
--import Mathlib.Data.Vector



def ℂ := Vector ℝ 2
def ℂ.Add : ℂ → ℂ → ℂ := fun z₁ z₂ => #v[z₁.get 1 + z₂.get 1, z₁.get 2 + z₂.get 2]

instance : Add ℂ where
  add z₁ z₂ := z₁.Add z₂

def ℂ.Mul : ℂ → ℂ → ℂ := fun z₁ z₂ =>
    #v[z₁.get 1 * z₂.get 1 - z₁.get 2 * z₂.get 2, z₁.get 1 * z₂.get 2 + z₂.get 1 * z₁.get 2]

instance : Mul ℂ where
  mul z₁ z₂ := z₁.Mul z₂

def goo (a : ℂ) := a * a

#check (#v[2,4] : ℂ)
