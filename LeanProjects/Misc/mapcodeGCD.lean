import Init.Data.Nat.Gcd

structure MapCode (I A X : Type) where
  ρ : I → X
  F : X → X
  π : X → A

class MapCode.Terminates (m : MapCode I A X) where
  σ : X → Nat
  wf : ∀ (x : X), m.F x ≠ x → σ (m.F x) < σ x

#print ToString

def MapCode.runTillFix [DecidableEq X] (m : MapCode I A X) [hm : m.Terminates] (x : X) : X :=
  let x' := m.F x
  if hx : x' = x
  then x
  else
    have hwf := hm.wf x
    have : hm.σ (m.F x) < hm.σ x := hwf hx
    MapCode.runTillFix m x'
  termination_by (hm.σ x)

def MapCode.run [DecidableEq X] (m : MapCode I A X) [hm : m.Terminates] (i : I) : A :=
  m.π <| m.runTillFix (m.ρ i)


class MapCode.Invariant (m : MapCode I A X) where
  f : I → A
  θ : X → A
  hInv : ∀ (x : X), θ (m.F x) = θ x
  hInit : ∀ (i : I), θ (m.ρ i) = f i
  hAns :∀ (x : X), x = m.F x → θ x = m.π x


def MapCode.runTillFixWithInvariant [DecidableEq X] (m : MapCode I A X)
    [hm : m.Terminates] [hinv : m.Invariant]
    (i : I) (x : X) (hxInv : hinv.θ x = hinv.f i) : { x : X // x = m.F x ∧ hinv.θ x = hinv.f i } :=
  let x' := m.F x
  let hx' : hinv.θ x' = hinv.f i := by
    simp [x', hinv.hInv x, hxInv]
  if hx : x' = x
  then ⟨x, by simp [x', hx, hxInv]⟩
  else
    have hwf := hm.wf x
    have : hm.σ (m.F x) < hm.σ x := hwf hx
    MapCode.runTillFixWithInvariant m i  x' hx'
  termination_by (hm.σ x)

def MapCode.runWithInvariant [DecidableEq X] (m : MapCode I A X) [hm : m.Terminates] [hinv : m.Invariant]
     (i : I) : { a : A // a = hinv.f i } :=
  let ⟨xout, ⟨hxFix, hxInv⟩⟩ := m.runTillFixWithInvariant i (m.ρ i) (hinv.hInit i)
  ⟨m.π xout, by
    rw [← hinv.hAns]
    · exact hxInv
    · apply hxFix
  ⟩

def mapcodeGcd : MapCode (Nat × Nat) Bool (Nat × Nat) where
  ρ := fun (a, b) => (a, b)
  F := fun (a, b) =>
    if b = 0 then (a, b)
    else (b, a % b)
  π := fun (a, _b) => decide (a = 1)

instance : MapCode.Terminates mapcodeGcd where
  σ := fun (a, b) => b
  wf := by
    simp [mapcodeGcd]
    intros a b
    intros hb
    intros h'
    simp [hb]
    apply Nat.mod_lt
    omega

def mapcodeGcd.f : Nat × Nat → Bool :=
  fun (a, b) => decide (Nat.gcd a b = 1)

instance : MapCode.Invariant mapcodeGcd where
  f := mapcodeGcd.f
  θ := mapcodeGcd.f
  hInv := by
    intros x
    simp [mapcodeGcd, mapcodeGcd.f]
    rcases x with ⟨a, b⟩
    simp
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]
      constructor
      · intros hgcd
        apply Nat.gcd_eq_one_iff .. |>.mpr
        intros c hca hcb
        have hc' : c ∣ a % b := by
          apply (Nat.dvd_mod_iff hcb).mpr hca
        have hc'' : c ∣ b.gcd (a % b) := by
            exact Nat.dvd_gcd hcb hc'
        rw [hgcd] at hc''
        simp at hc''
        simp [hc'']
      · intros h
        have := Nat.gcd_eq_one_iff .. |>.mp h
        · sorry
  hInit := by
    intros x
    rcases x with ⟨a, b⟩
    simp [mapcodeGcd, mapcodeGcd.f]
  hAns := by
    simp [mapcodeGcd, mapcodeGcd.f]
    intros x y
    intros hy
    rcases y with rfl | y
    · simp
    · simp at hy
      obtain ⟨rfl, hy⟩ := hy
      constructor
      · intros hgcd
        have := Nat.gcd_eq_one_iff .. |>.mp hgcd
        apply this
        · simp
        · simp
      · intros h
        simp [h]
