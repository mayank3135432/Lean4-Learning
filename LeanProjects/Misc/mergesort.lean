import Mathlib
--import LeanCopilot

#check List.argmin_eq_none
#check Option.get
#check Option.isSome
#check Option.ne_none_iff_isSome
#check Finset.sort
#check Finset.mem_sort
#check Finset.sort_toFinset

-- The generic Mapcode (verified) structure, extending MapCodeUnverified [26, 27].
-- It includes components for formal verification: specification, bound function, invariant, and their proofs.
structure Mapcode (I : Type u) (A : Type v) (X : Type w) [DecidableEq X] where
  ρ : I → X
  F : X → X
  π : X → A
  f : I → A -- Specification map
  σ : X → Nat -- Bound function for termination
  θ : X → A -- Invariant function

  wf: -- Well-foundedness condition (proof that σ decreases) [14, 26]
    ∀ x : X, (F x ≠ x) → σ (F x) < σ x

  invariant : -- Invariant properties (initial, preservation, agreement at fixed points) [14, 26]
    (∀ i : I, θ (ρ i) = f i) -- Initial condition
    ∧ (∀ x : X, θ (F x) = θ x) -- Preservation
    ∧ (∀ x : X, (F x = x) → θ x = π x) -- Agreement at fixed points

namespace Mapcode
variable {I : Type u} {A : Type v} {X : Type w} [DecidableEq X]

-- `runTillFix` with invariant for verified Mapcode, returning the fixed point along with a proof of invariant preservation [14, 24].
def runTillFix (m : Mapcode I A X) (x : X) : {xFix: X // m.F xFix = xFix ∧ (m.θ xFix = m.θ x)} :=
  let x' := (m.F x)
  if hx : x' = x then
    ⟨ x, ⟨hx, rfl⟩ ⟩
  else
    let ⟨xf, ⟨hfix, hθ⟩⟩ := m.runTillFix x'
    ⟨xf, ⟨ hfix,
      hθ.trans (m.invariant.right.left x) ⟩⟩
  termination_by (m.σ x) -- Termination is guaranteed by the bound function σ [24, 28]
  decreasing_by
    apply m.wf
    intro h
    contradiction

-- `runWithProof` for verified Mapcode, returning a result along with a proof of its correctness [24, 28].
def runWithProof (m : Mapcode I A X) (i : I) : { a : A // a = m.f i } :=
  let x₀ := m.ρ i
  let ⟨ xout, ⟨hFix, hθ⟩ ⟩ := m.runTillFix x₀
  let result := m.π xout
  ⟨ result, by
    have hInit : m.θ x₀ = m.f i := by
      exact m.invariant.left i
    have hFix_prop : m.F xout = xout → m.θ xout = result := by
      apply m.invariant.right.right
    simp_all
  ⟩
end Mapcode

-- Primitives



def h_l (a : List ℕ) : List ℕ :=
  a.take ((a.length + 1) / 2)

def h_r (a : List ℕ) : List ℕ :=
  a.drop ((a.length + 1) / 2)

#eval h_l [1,2,3,4,5]  -- [1,2,3]
#eval h_r [1,2,3,4,5]  -- [4,5]

#eval [1,2,3,4,5] ≤ [5,2,3,4,5]
#eval [5,2,3,4,5] ≤ [1,2,3,4,5]
#eval [1,2,3,4] ≤ [1,2,3,4,5]
#eval h_l [1,2,3,4]    -- [1,2]
#eval h_r [1,2,3,4]    -- [3,4]

def htree (a : List ℕ) (n : ℕ) : Finset (List ℕ) :=
  if hn : n = 0 then {a}
  else by
    have setl := (htree a (n - 1)).image h_l
    have setr := (htree a (n - 1)).image h_r
    exact {a} ∪ setl ∪ setr
theorem arr_in_tree : ∀ (a : List ℕ) (n : ℕ) , a ∈ htree a n := by
  intro a n
  unfold htree
  split_ifs with hcond
  exact Finset.mem_singleton.mpr rfl
  refine Finset.mem_union_left (Finset.image h_r (htree a (n - 1))) ?_
  refine Finset.mem_union.mpr ?_
  refine Or.symm (Or.inr ?_)
  exact Finset.mem_singleton.mpr rfl
  -- `apply?` tactic carried me all the way

theorem left_child_in_tree_if_arr_in_tree : ∀ (a arr : List ℕ) (n : ℕ) , arr ∈ htree a n → (h_l arr) ∈ htree a (n + 1) := by
  intros a arr n h;
  unfold htree; aesop;

theorem right_child_in_tree_if_arr_in_tree : ∀ (a arr : List ℕ) (n : ℕ) , arr ∈ htree a n → (h_r arr) ∈ htree a (n + 1) := by
  intros a arr n h
  unfold htree
  aesop
  -- holy moly this is asome serious magic . like oh my god .


#eval do
  let x := htree [1,2,3,4] 1
  IO.println (x.sort (fun a b => a ≤ b))
-- see, see, say you wanna see result with big lists at start and small at end
-- but to have the sort funcrtion do it is difficult. Must prove DecidableRel, isTrans and AntiSymm
-- to much effort for somethign only to make display prettier.
-- No actual effect on System
-- Can't I simply do it ?

#check Nat.clog

def I := List ℕ
def A := List ℕ
def X (a : I) := {b : List ℕ // b ∈ htree a (Nat.clog 2 a.length)} → Option (List ℕ)

def iρi {a : I} : I → X a := by
  intro
  exact fun _ => none

#check List.cons
#check List.head

def isSorted (l : List ℕ) : Prop :=
  match l with
    | [] => True
    | a :: as =>  (isSorted as) ∧ (∀ x ∈ as, a ≤ x)

theorem tail_sorted (arr : List ℕ) : isSorted arr → isSorted (arr.tail) := by
  intro harr
  unfold isSorted at harr
  cases htail : arr with
    | nil =>
      unfold isSorted
      simp
    | cons a as =>
      simp [htail] at harr
      simp
      exact harr.left

#check List.tail
#eval [3,2,5,1].tail
#eval [3].tail
def emlis : List ℕ := []
#eval emlis.tail

def merge (la : List ℕ) (lb : List ℕ) : List ℕ :=
  match la, lb with
  | [], _ => lb
  | _, [] => la
  | a :: as, b :: bs =>
    if a ≤ b then
      a :: merge as (b :: bs) -- 'as' is shorter than 'a::as'
    else
      b :: merge (a :: as) bs -- 'bs' is shorter than 'b::bs'

/- theorem hmerge_member (la : List ℕ) (lb : List ℕ) : ∀ x ∈ merge la lb, x ∈ la ∨ x ∈ lb := by
  intro y hy
  rw [or_iff_not_imp_left]
  intro hynla
  unfold merge at hy
  aesop

  sorry
 -/
theorem hmerge_member (la lb : List ℕ) : ∀ x ∈ merge la lb, x ∈ la ∨ x ∈ lb := by
  induction la, lb using merge.induct
  · rename_i lx
    intro x
    simp only [List.not_mem_nil, false_or]
    intro ha
    unfold merge at ha
    exact ha

  · rename_i lx hlx
    unfold merge
    simp only [List.not_mem_nil, or_false, imp_self, implies_true]

  · rename_i a as b bs hab hlx
    unfold merge
    simp only [List.mem_cons]
    intro x hx
    simp_all only [List.mem_cons, ↓reduceIte]
    cases hx with
    | inl h =>
      subst h
      simp_all only [true_or]
    | inr h_1 =>
        --rw [or_iff_not_imp_left]
        apply hlx at h_1
        rw [or_assoc]
        right
        exact h_1
  · rename_i a as b bs hab hl
    unfold merge
    simp only [List.mem_cons]
    sorry


#check or_iff_not_imp_left
example {P Q : Prop} (hpq : P ∨ Q) : ¬P → Q := by
  rw [←or_iff_not_imp_left]
  exact hpq

example (h1 : False) : 1=2 := by
  exact False.elim h1

#eval merge [1,2,3] [4,5,6]
#eval merge [1,3,9] [2,5,6]
--#eval List.merge (fun a b => a ≤ b) [1,3,9]
#check List.merge

-- screw my life
-- did NOT realise there was already a library function

theorem hmerge (la lb : List ℕ) (hla : isSorted la) (hlb : isSorted lb) : isSorted (merge la lb) := by
  induction la, lb using merge.induct
  rename_i x
  unfold merge
  exact hlb
  rename_i x hx
  unfold merge
  simp
  exact hla
  rename_i a as b bs h ih1
  unfold merge
  aesop
  have := ih1 hla.left
  constructor
  exact this

  · intro x
    unfold merge
    intro hx

    sorry

  sorry
