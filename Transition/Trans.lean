--import MyProject.Data.Proofs

-- few helper definitons
def ExistsUnique {α : Type u} (p : α → Prop) : Prop :=
  ∃ x : α, p x ∧ ∀ y : α, p y → y = x
macro "∃!" x:ident " : " t:term ", " b:term : term => `(ExistsUnique (fun ($x : $t) => $b))
macro "∃!" x:ident ", " b:term : term => `(ExistsUnique (fun $x => $b))


def isReflexive (r : α → α → Prop) : Prop := ∀ a : α, r a a
def isSymm (r : α → α → Prop) : Prop := ∀ a b : α, r a b → r b a
def isTransitive (r : α → α → Prop) : Prop := ∀ a b c : α, r a b → r b c → r a c

-- function : CamelCase
-- types, typeclasses : Capitalised
-- theorems : snake_case
-- abbrev : ALL CAPS

@[grind]
inductive TransGen {α : Sort u} (r : α → α → Prop) : α → α → Prop
  | single {x y : α} : r x y → TransGen r x y
  | tail {x y z : α} : TransGen r x y → r y z → TransGen r x z

theorem TransGen.transitive {α : Sort u} {r : α → α → Prop} :
  isTransitive (TransGen r) := by
  unfold isTransitive
  intro a b c hab hbc
  induction hbc with
  | single h => exact TransGen.tail hab h
  | tail _ h ih => exact TransGen.tail ih h


theorem transGen_cases {α : Type u} {R : α → α → Prop} {a c : α} (h : TransGen R a c) :
    R a c ∨ ∃ b, R a b ∧ TransGen R b c := by
  induction h with
  | single h_ac =>
    exact Or.inl h_ac
  | tail hab hbc ih =>
    rcases ih with h_ab | ⟨d, h_ad, h_db⟩
    · right
      rename_i y z
      refine ⟨y, ?_⟩
      exact ⟨h_ab, TransGen.single hbc⟩
    · right
      refine ⟨d, ?_⟩
      exact ⟨h_ad, TransGen.tail h_db hbc⟩

@[grind]
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

theorem ReflTransGen.transitive {α : Sort u} {r : α → α → Prop} {a b c} :
  ReflTransGen r a b → ReflTransGen r b c → ReflTransGen r a c := by
  intro hab hbc
  induction hbc with
  | refl => exact hab
  | tail _ h ih => grind [ReflTransGen]

theorem ReflTransGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, ReflTransGen r a a := by grind

@[grind]
inductive ReflGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflGen r a a
  | single {b : α} : r a b → ReflGen r a b

theorem ReflGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, ReflGen r a a := by grind

@[grind]
inductive EqvGen (r : α → α → Prop) : α → α → Prop
  | rel x y : r x y → EqvGen r x y
  | refl x : EqvGen r x x
  | symm x y : EqvGen r x y → EqvGen r y x
  | trans x y z : EqvGen r x y → EqvGen r y z → EqvGen r x z

theorem EqvGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, EqvGen r a a := by grind

theorem EqvGen.symmetric {α : Sort u} {r : α → α → Prop} :
  ∀ x y : α, EqvGen r x y → EqvGen r y x := by grind

theorem EqvGen.transitive {α : Sort u} {r : α → α → Prop} {a b c} :
  EqvGen r a b → EqvGen r b c → EqvGen r a c := by
  intro hab hbc
  induction hbc with
  | rel hr he => grind
  | refl => exact hab
  | symm _ _ => grind
  | trans _ h ih => grind [ReflTransGen]

namespace ars

universe u

/-- An abstract reduction system is simply a binary relation. -/
abbrev ARS (α : Type u) := α → α → Prop

variable {α β γ : Type u}


/-- Composition of two relations. -/
def RelComp (R : α → β → Prop) (S : β → γ → Prop) :
    α → γ → Prop :=
  fun a c => ∃ b, R a b ∧ S b c


infixr:80 " ;; " => RelComp

variable (R : ARS α)

/-- Identity relation (→⁰). -/
def idRel : ARS α :=
  fun a b => a = b


def pow : Nat → ARS α
| 0 => idRel
| n + 1 => R ;; pow n

def inv : ARS α :=
  fun a b => R b a

def symm : ARS α:=
  fun a b => R a b ∨ R b a


abbrev trans := TransGen R -- →+

abbrev reflTrans := ReflTransGen R -- →∗

abbrev symmTrans := TransGen (symm R)

abbrev symmReflTrans := ReflTransGen (symm R) -- ↔∗

abbrev equiv := EqvGen R

def joinable (a b : α) : Prop := ∃ c : α, (reflTrans R a c) ∧ (reflTrans R b c)

def isnormalform (a' : α) : Prop := ∀ x : α , ¬ R a' x

def isnormalformof (a' a : α) : Prop := reflTrans R a a' ∧ isnormalform R a'

def ChurchRosser : Prop := ∀ x y : α, symmReflTrans R x y ↔ joinable R x y

def Normalizing : Prop := ∀ a : α, ∃ a' : α, isnormalformof R a' a

def Terminating : Prop :=
  WellFounded (fun a b => R b a)

def confluent : Prop := ∀ x y z : α, reflTrans R x y → reflTrans R x z → joinable R y z
def semi_confluent : Prop := ∀ x y z : α, R x y → reflTrans R x z → joinable R y z
def locally_confluent : Prop := ∀ x y z : α, R x y → R x z → joinable R y z

end ars



def ars.WellInd (R : ars.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, R a b → (P b)) → (P a)) → ∀ a : α, P a

theorem ars.hInd' {R : ars.ARS α} : ars.Terminating R → ars.WellInd R :=
  fun h Q hQ a ↦ h.induction (C := Q) a hQ


theorem ars.hInd {R : ars.ARS α} : ars.Terminating R ↔ ars.WellInd R :=  by
  constructor
  · intro h
    unfold ars.WellInd
    intro Q hQ a
    exact h.induction (C := Q) a hQ
  · intro h
    unfold ars.Terminating
    apply WellFounded.intro
    apply h (fun x => Acc (fun a b => R b a) x)
    intro a ha
    exact Acc.intro a ha

def ars.WellStrongInd (R : ars.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, ars.trans R a b → (P b)) → (P a)) → ∀ a : α, P a


theorem ars.Inductions_Equivalent (R : ars.ARS α) : ars.WellInd R ↔ ars.WellStrongInd R := by
  constructor
  · -- Direction: WellInd R → WellStrongInd R
    intro h P hP a
    -- We define a stronger predicate: Q x := ∀ c, trans R x c → P c
    have hQ : ∀ x, ∀ c, ars.trans R x c → P c := by
      unfold ars.WellInd at h
      apply h (fun x => ∀ c, ars.trans R x c → P c)
      intro x ih c h_xc
      -- Deconstruct the transitive relation from x to c
      rcases transGen_cases h_xc with h_xc' | ⟨b, h_xb, h_bc⟩
      · -- Case 1: R x c (single step)
        apply hP
        exact ih c h_xc'
      · -- Case 2: R x b ∧ trans R b c (multiple steps)
        exact ih b h_xb c h_bc
    -- Now show P a using the strengthened predicate hQ
    apply hP
    intro b hab
    exact hQ a b hab
  · -- Direction: WellStrongInd R → WellInd R
    intro h P hP a
    unfold ars.WellStrongInd at h
    apply h P
    intro x ih
    apply hP
    intro y hxy
    apply ih
    exact TransGen.single hxy

theorem ConfluentImpliesLocallyConfluentent (R : ars.ARS α) :
  ars.confluent R → ars.locally_confluent R := by
  intro h
  unfold ars.locally_confluent
  intro x y z hxy hxz
  -- Lift the single steps hxy : R x y and hxz : R x z to reflexive-transitive closures
  have hxy_star : ars.reflTrans R x y := ReflTransGen.tail ReflTransGen.refl hxy
  have hxz_star : ars.reflTrans R x z := ReflTransGen.tail ReflTransGen.refl hxz
  -- Apply the confluence hypothesis h to the lifted steps
  exact h x y z hxy_star hxz_star
-- ONLY TILL THIS

--example : ∃ R : ars.ARS α, ¬ (ars.locally_confluent R → ars.confluent R) := by

/- theorem Newmen_theorem (R : ars.ARS α) : ars.locally_confluent R → ars.Terminating R → ars.confluent R := by
  sorry
 -/



/-
# Questions
**Questions**
 -/

/-
1. An confluent and terminating ars will have a unique normal form
 -/
namespace confluent_terminating_implies_unique_normal_form

theorem isnormalform_reflTrans {α : Type u} {R : ars.ARS α} {b d : α}
    (h_nf : ars.isnormalform R b) (h_path : ars.reflTrans R b d) : b = d := by
  induction h_path with
  | refl => rfl
  | tail _ h_step ih =>
    -- h_step : R y d
    -- ih : b = y
    subst ih
    -- Since b is a normal form, R b d is impossible
    rename_i c a
    exact (h_nf c h_step).elim

theorem terminating_imp_normalizing {α : Type u} {R : ars.ARS α} (h : ars.Terminating R) :
    ars.Normalizing R := by
  unfold ars.Normalizing
  unfold ars.isnormalformof
  intro a
  -- 1. Perform well-founded induction on `a` using the termination of `R`
  apply h.induction (C := fun a => ∃ a', ars.reflTrans R a a' ∧ ars.isnormalform R a') a
  intro a ih
  -- 2. Case analysis on whether `a` can transition to some `y`
  by_cases h_step : ∃ y, R a y
  · -- Case: `a` can reduce to some `y`
    rcases h_step with ⟨y, hay⟩
    -- Apply the induction hypothesis to `y` to get its normal form `a'`
    rcases ih y hay with ⟨a', hya', hnf⟩
    refine ⟨a', ?_, hnf⟩
    -- Prepend the single step `R a y` to `y →* a'` using transitivity
    have hay_star : ars.reflTrans R a y := ReflTransGen.tail ReflTransGen.refl hay
    exact ReflTransGen.transitive hay_star hya'
  · -- Case: `a` cannot transition (it is already a normal form)
    refine ⟨a, ReflTransGen.refl, ?_⟩
    unfold ars.isnormalform
    intro y hy
    exact h_step ⟨y, hy⟩


theorem unique_normal_form {α : Type u} {R : ars.ARS α} (h_conf : ars.confluent R) (a b c : α)
    (hb : ars.isnormalformof R b a) (hc : ars.isnormalformof R c a) : b = c := by
  -- Deconstruct normal form hypotheses into reduction path and normal form status
  rcases hb with ⟨hab, hnb⟩
  rcases hc with ⟨hac, hnc⟩
  -- By confluence, because a reduces to b and c, they must be joinable
  rcases h_conf a b c hab hac with ⟨d, hbd, hcd⟩
  -- Since b is in normal form, b = d
  have hbd_eq := isnormalform_reflTrans hnb hbd
  -- Since c is in normal form, c = d
  have hcd_eq := isnormalform_reflTrans hnc hcd
  -- Thus, b = c
  exact hbd_eq.trans hcd_eq.symm

theorem confluent_terminating_unique_normal_form {α : Type u} {R : ars.ARS α}
    (h_conf : ars.confluent R) (h_term : ars.Terminating R) (a : α) :
    ∃! a', ars.isnormalformof R a' a := by
  -- 1. Existence: From termination, we know the system is normalizing
  have h_norm : ars.Normalizing R := terminating_imp_normalizing h_term
  rcases h_norm a with ⟨a', ha'⟩
  refine ⟨a', ha', ?_⟩
  -- 2. Uniqueness: From confluence, any other normal form y must equal a'
  intro y hy
  exact unique_normal_form h_conf a y a' hy ha'

end confluent_terminating_implies_unique_normal_form

/- Theorem 2.1.5 TRaAt
2. Show that the following are equivalent
· Confluence
· Church Rosser
· semiConfluent
-/
namespace Theorem_2_1_5
-- Helper 1: symm is symmetric
theorem symm_symm {α : Type u} {R : ars.ARS α} {x y : α} (h : ars.symm R x y) : ars.symm R y x := by
  unfold ars.symm at h ⊢
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

-- Helper 2: symmReflTrans is symmetric
theorem symmReflTrans_symm {α : Type u} {R : ars.ARS α} {x y : α} (h : ars.symmReflTrans R x y) :
    ars.symmReflTrans R y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h_step ih =>
    have h_cb : ars.symm R _ _ := symm_symm h_step
    have h_cb_star : ars.symmReflTrans R _ _ := ReflTransGen.tail ReflTransGen.refl h_cb
    exact ReflTransGen.transitive h_cb_star ih

-- Helper 3: Any one-way reduction path is also a symmetric equivalence path
theorem reflTrans_to_symmReflTrans {α : Type u} {R : ars.ARS α} {x y : α} (h : ars.reflTrans R x y) :
    ars.symmReflTrans R x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h_step ih =>
    have h_step_symm : ars.symm R _ _ := Or.inl h_step
    exact ReflTransGen.tail ih h_step_symm

-- Helper 4: If a system is confluent, equivalent elements are joinable
theorem symmReflTrans_imp_joinable {α : Type u} {R : ars.ARS α} (h_conf : ars.confluent R) {a b : α}
    (h : ars.symmReflTrans R a b) : ars.joinable R a b := by
  induction h with
  | refl =>
    unfold ars.joinable
    exact ⟨a, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ h_step ih =>
    unfold ars.joinable at ih ⊢
    rcases ih with ⟨y, hay, hxy⟩
    unfold ars.symm at h_step
    rcases h_step with h_step_left | h_step_right
    · -- Case: R x b (divergence step)
      rename_i b' c' ha
      have hxb_star : ars.reflTrans R b' c' := ReflTransGen.tail ReflTransGen.refl h_step_left
      rcases h_conf b' y c' hxy hxb_star with ⟨z, hyz, hbz⟩
      refine ⟨z, ?_⟩
      --grind [ReflTransGen.transitive]
      refine ⟨ReflTransGen.transitive hay hyz, hbz⟩
    · -- Case: R b x (divergence step)
      rename_i b' c' ha
      have hbx_star : ars.reflTrans R c' b' := ReflTransGen.tail ReflTransGen.refl h_step_right
      refine ⟨y, ?_⟩
      refine ⟨hay, ReflTransGen.transitive hbx_star hxy⟩

theorem ChurchRosserIffConfluent (R : ars.ARS α) : ars.ChurchRosser R ↔ ars.confluent R := by
  constructor
  · unfold ars.ChurchRosser
    unfold ars.confluent
    intro hcr a b c hab hac
    specialize hcr b c
    have t₁ : ars.symmReflTrans R b a := symmReflTrans_symm (reflTrans_to_symmReflTrans hab)
    have t₂ : ars.symmReflTrans R b c := by
      have hac_star : ars.symmReflTrans R a c := reflTrans_to_symmReflTrans hac
      exact ReflTransGen.transitive t₁ hac_star
    exact hcr.mp t₂
  · unfold ars.confluent
    unfold ars.ChurchRosser
    intro hconf a b
    constructor
    · intro hsymm
      exact symmReflTrans_imp_joinable hconf hsymm
    · unfold ars.joinable
      intro hjoin
      rcases hjoin with ⟨c, hc⟩
      have t₁ : ars.symmReflTrans R a c := reflTrans_to_symmReflTrans hc.1
      have t₂ : ars.symmReflTrans R b c := reflTrans_to_symmReflTrans hc.2
      have t₂_symm : ars.symmReflTrans R c b := symmReflTrans_symm t₂
      exact ReflTransGen.transitive t₁ t₂_symm


theorem ConfluentIffsemiConfluent (R : ars.ARS α) : ars.confluent R ↔ ars.semi_confluent R := by
  constructor
  · unfold ars.confluent
    unfold ars.semi_confluent
    intro hconf
    unfold ars.joinable
    unfold ars.reflTrans
    intro x y z Rxy hreft
    -- 1. Lift the single step `Rxy : R x y` to `ReflTransGen R x y`
    have hxy_star : ReflTransGen R x y := ReflTransGen.tail ReflTransGen.refl Rxy
    -- 2. Apply the confluence hypothesis to get the join
    exact hconf x y z hxy_star hreft
  · unfold ars.confluent
    unfold ars.semi_confluent
    intro hconf
    unfold ars.joinable
    unfold ars.reflTrans
    intro x y z hxy hxz
    -- 1. Perform induction on the transition path `hxy : ReflTransGen R x y`
    induction hxy generalizing z with
    | refl =>
      -- Base Case: x = y, so z is the trivial join point
      exact ⟨z, hxz, ReflTransGen.refl⟩
    | tail hab hbc ih =>
      -- Inductive Step: x ⟶* b ⟶ y
      -- Apply the induction hypothesis on `b` to join `y` and `z` through `v`
      have ⟨v, hbv, hzv⟩ := ih z hxz
      -- Apply semi-confluence at `b` to join `y` and `v` at `w`
      have ⟨w, hyw, hvw⟩ := hconf _ _ _ hbc hbv
      -- Connect the paths together at `w` using transitivity
      refine ⟨w, hyw, ?_⟩
      exact ReflTransGen.transitive hzv hvw


end Theorem_2_1_5


/-
3. R is transitive iff R* is transitive
 -/
namespace Excersice_2_4
theorem Acc_iff_of_iff {α : Sort u} {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y ↔ r₂ x y) (x : α) :
    Acc r₁ x ↔ Acc r₂ x := by
  constructor
  · intro h1
    induction h1 with
    | intro x _ ih =>
      apply Acc.intro
      intro y hy
      exact ih y ((h y x).mpr hy)
  · intro h2
    induction h2 with
    | intro x _ ih =>
      apply Acc.intro
      intro y hy
      exact ih y ((h y x).mp hy)

theorem wellFounded_iff_of_iff {α : Sort u} {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y ↔ r₂ x y) :
    WellFounded r₁ ↔ WellFounded r₂ := by
  constructor
  · intro wf
    apply WellFounded.intro
    intro x
    exact (Acc_iff_of_iff h x).mp (wf.apply x)
  · intro wf
    apply WellFounded.intro
    intro x
    exact (Acc_iff_of_iff h x).mpr (wf.apply x)

-- If an element is accessible in r, it is accessible in TransGen r
theorem Acc_transGen {α : Sort u} {r : α → α → Prop} {x : α} (h : Acc r x) : Acc (TransGen r) x := by
  induction h with
  | intro x _ ih =>
    apply Acc.intro
    intro y hy
    cases hy with
    | single h_yx => exact ih y h_yx
    | tail h_yz h_zx =>
      have ih_z : Acc (TransGen r) _ := ih _ h_zx
      cases ih_z with
      | intro _ ih_z' => exact ih_z' y h_yz

theorem Acc_of_transGen {α : Sort u} {r : α → α → Prop} {x : α} (h : Acc (TransGen r) x) :
  Acc r x := by
  induction h with
  | intro x _ ih =>
    apply Acc.intro
    intro y hy
    exact ih y (TransGen.single hy)
-- Show that →+ is Terminating iff → is Terminating

-- The main equivalence theorem for transitive closures
theorem wellFounded_transGen {α : Sort u} {r : α → α → Prop} :
  WellFounded (TransGen r) ↔ WellFounded r := by
  constructor
  · intro h
    apply WellFounded.intro
    intro x
    exact Acc_of_transGen (h.apply x)
  · intro h
    apply WellFounded.intro
    intro x
    exact Acc_transGen (h.apply x)

theorem transGen_inv {α : Type u} (R : ars.ARS α) (x y : α) :
    TransGen (fun a b => R b a) x y ↔ TransGen R y x := by
  constructor
  · intro h
    induction h with
    | single h => exact TransGen.single h
    | tail _ h_bc ih =>
      have h_cb : TransGen R _ _ := TransGen.single h_bc
      exact TransGen.transitive _ _ _ h_cb ih
  · intro h
    induction h with
    | single h => exact TransGen.single h
    | tail _ h_bc ih =>
      have h_cb : TransGen (fun a b => R b a) _ _ := TransGen.single h_bc
      exact TransGen.transitive _ _ _ h_cb ih

theorem TransTermiffRelTerm {α : Type u} (R : ars.ARS α) :
    ars.Terminating (ars.trans R) ↔ ars.Terminating R := by
  unfold ars.Terminating
  unfold ars.trans
  have h_eq : ∀ a b, (fun x y => TransGen R y x) a b ↔ TransGen (fun x y => R y x) a b := by
    intro a b
    exact (transGen_inv R a b).symm
  rw [wellFounded_iff_of_iff h_eq]
  exact wellFounded_transGen
end Excersice_2_4

/-
4. An ars defined on Nat ⨯ Nat is given by
(i + 1, j) → (i, j)
(i, j + 1) → (i, j)
Show that it is Terminating
 -/
namespace proveThisIsTerminating
def relm : ars.ARS (Nat × Nat) := fun a₁ a₂ =>
  match a₁, a₂ with
  | (0, m + 1), (a, b) => 0 = a ∧ m = b
  | (m + 1, n), (p, q) => (m = p ∧ n = q) ∨ (m + 1 = p ∧ n = q + 1)
  | _, _ => False

namespace relmBoolcheck
def relmCheck : (Nat × Nat) → (Nat × Nat) → Bool := fun a₁ a₂ =>
  match a₁, a₂ with
  | (0, m + 1), (a, b) => 0 = a ∧ m = b
  | (m + 1, n), (p, q) => (m = p ∧ n = q) ∨ (m + 1 = p ∧ n = q + 1)
  | _, _ => False
#eval relmCheck (0,4) (0,3)
#eval relmCheck (6,7) (5,7)
end relmBoolcheck


#print WellFounded.intro

example : ars.Terminating relm := by
  unfold ars.Terminating
  apply WellFounded.intro
  intro (n, m)
  induction n generalizing m with
  | zero =>
    induction m with
    | zero =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      grind
    | succ n hn =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩
      grind
  | succ n hn =>
    induction m with
    | zero =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact hn 0
      · contradiction
    | succ m ih_m =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact hn (m + 1)
      · injection h2 with hq
        rcases hq with rfl
        grind

end proveThisIsTerminating
