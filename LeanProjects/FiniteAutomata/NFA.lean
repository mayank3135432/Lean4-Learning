import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic


structure NonDeterministicFAwithoutEpsilonTrans (α β : Type) [DecidableEq α] [DecidableEq β] where
  State : Finset α
  Alphabet : Finset β

  Transition : α → β → α → Prop
  [decidable_transition : ∀ q a q', Decidable (Transition q a q')]
  transition_mem :
    ∀ {q a q'},
      q ∈ State →
      a ∈ Alphabet →
      Transition q a q' → q' ∈ State
  transition_alphabet_mem : ∀ {q a q'}, Transition q a q' → a ∈ Alphabet
  startState : α
  start_mem : startState ∈ State

  Final : Finset α
  final_subset : Final ⊆ State


instance {α β : Type} [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) (q : α) (a : β) (q' : α) :
  Decidable (N.Transition q a q') :=
  N.decidable_transition q a q'

@[grind]
inductive Run (α β : Type) [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) :
  α → List β → α → Prop
  | nil (q) : Run α β N q [] q
  | step (q a q' w r) :
      N.Transition q a q' →
      Run α β N q' w r →
      Run α β N q (a :: w) r

theorem stepF (α β : Type) [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) (q' a r w q) :
  N.Transition q' a r →
  Run α β N q w q' →
  Run α β N q (w ++ [a]) r := by
  intro hN R
  induction R <;> grind

def NFAwAcceptsInput (α β : Type) [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) (Input : List β) : Prop :=
  ∃ qf ∈ N.Final, Run α β N N.startState Input qf

theorem run_mem {α β : Type} [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) {q₁ q₂ : α} {w : List β}
  (h_q₁ : q₁ ∈ N.State) (h_w : ∀ x ∈ w, x ∈ N.Alphabet) (R : Run α β N q₁ w q₂) :
  q₂ ∈ N.State := by
  -- Proved easily by induction on R using N.transition_mem
  induction R
  · grind
  · rename_i q a q' w' r hN hRun a_ih
    have : q' ∈ N.State := @N.transition_mem q a q' h_q₁ (by grind) hN
    exact a_ih this (by grind)

theorem run_alphabet {α β : Type} [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) {q₁ q₂ : α} {w : List β}
  (R : Run α β N q₁ w q₂) : ∀ x ∈ w, x ∈ N.Alphabet := by
  induction R with
  | nil q =>
    -- Base Case: w = []
    simp
  | step q a q' as qf h_trans R_rest ih =>
    -- Inductive Step: w = a :: as
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · -- Case: x = a
      exact N.transition_alphabet_mem h_trans
    · -- Case: x ∈ as
      exact ih x hx

mutual
@[grind, grind ., grind =>]
def traverse_loop (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (w : List β)
  (R : Run α β N q₁ w q₂) (a : β) (as : List β) :
  List α → Option { qf : α // Run α β N q₁ (w ++ a :: as) qf ∧ qf ∈ N.Final }
  | [] => none
  | qq :: qqs =>
    if h_trans : N.Transition q₂ a qq then
      let R_next := stepF α β N q₂ a qq w q₁ h_trans R
      match traverse α β N q₁ qq (w ++ [a]) R_next as with
      | some res =>
        let good : (w ++ [a]) ++ as = w ++ a :: as := by grind
        some ⟨res.val, by
          have h_prop := res.property
          grind⟩
      | none => traverse_loop α β N q₁ q₂ w R a as qqs
    else
      traverse_loop α β N q₁ q₂ w R a as qqs


--  The refactored traverse function.
@[grind, grind ., grind =>]
def traverse (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (w : List β)
  (R : Run α β N q₁ w q₂) (Input : List β) :
  Option { qf : α // Run α β N q₁ (w ++ Input) qf ∧ qf ∈ N.Final } :=
  match Input with
  | [] =>
    if hq₂ : q₂ ∈ N.Final then some ⟨q₂, by grind⟩ else none
  | a :: as =>
    traverse_loop α β N q₁ q₂ w R a as (N.State.sort (· ≤ ·))

end
theorem traverse_loop_eq_none {α β : Type} [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (w : List β) (R : Run α β N q₁ w q₂) (a : β) (as : List β) (qqs : List α) :
  (traverse_loop α β N q₁ q₂ w R a as qqs) = none ↔
    ∀ qq ∈ qqs, ∀ (h : N.Transition q₂ a qq),
      (traverse α β N q₁ qq (w ++ [a]) (stepF α β N q₂ a qq w q₁ h R) as) = none := by
  induction qqs with
  | nil =>
    -- Base Case: empty list of states
    simp [traverse_loop]
  | cons qq qqs ih =>
    -- Inductive Step: qq :: qqs
    rw [traverse_loop]
    split_ifs with h_trans
    · -- Case 1: N.Transition q₂ a qq is true
      -- Destruct the traverse call directly, recording the equality in h_trav
      cases h_trav : traverse α β N q₁ qq (w ++ [a]) (stepF α β N q₂ a qq w q₁ h_trans R) as with
      | some res =>
        -- Simplify using the evaluated match result
        simp only [h_trav]
        constructor
        · intro h_none
          -- some ... = none is impossible
          contradiction
        · intro h_all
          -- Specialize our hypothesis to qq (head of the list) and h_trans
          grind
      | none =>
        -- Simplify using the evaluated none match
        simp only [h_trav]
        rw [ih]
        simp only [List.mem_cons]
        constructor
        · intro h_loop x hx h_tr
          rcases hx with rfl | hx
          · -- Subcase: x = qq
            have : h_tr = h_trans := rfl
            subst this
            exact h_trav
          · -- Subcase: x ∈ qqs
            exact h_loop x hx h_tr
        · intro h_all x hx h_tr
          exact h_all x (Or.inr hx) h_tr
    · -- Case 2: ¬ N.Transition q₂ a qq
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · intro h x h_disj h_tr
        rcases h_disj with rfl | hx
        · contradiction
        · exact h x hx h_tr
      · intro h x hx h_tr
        exact h x (Or.inr hx) h_tr

theorem traverse_loop_isNone {α β : Type} [DecidableEq α] [DecidableEq β] [LinearOrder α]
(N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
(q₁ q₂ : α) (w : List β) (R : Run α β N q₁ w q₂) (a : β) (as : List β) (qqs : List α) :
(traverse_loop α β N q₁ q₂ w R a as qqs).isNone ↔
∀ qq ∈ qqs, ∀ (h : N.Transition q₂ a qq),
(traverse α β N q₁ qq (w ++ [a]) (stepF α β N q₂ a qq w q₁ h R) as).isNone := by
  induction qqs with
  | nil =>
  -- Base Case: empty list of states
  simp [traverse_loop]
  | cons qq qqs ih =>
  -- Inductive Step: qq :: qqs
  rw [traverse_loop]
  split_ifs with h_trans
  · -- Case 1: N.Transition q₂ a qq is true
    -- Destruct the traverse call directly, recording the equality in h_trav
    cases h_trav : traverse α β N q₁ qq (w ++ [a]) (stepF α β N q₂ a qq w q₁ h_trans R) as with
    | some res =>
    -- Simplify using the evaluated match result
    simp only [h_trav]
    grind
    | none =>
    -- Simplify using the evaluated none match
    simp only [h_trav]
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · intro h_loop x hx h_tr
      rcases hx with rfl | hx
      · -- Subcase: x = qq
        have : h_tr = h_trans := rfl
        subst this
        rw [h_trav]
        rfl
      · -- Subcase: x ∈ qqs
        exact h_loop x hx h_tr
    · intro h_all x hx h_tr
      grind
  · -- Case 2: ¬ N.Transition q₂ a qq
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · grind
    · intro h x hx h_tr
      exact h x (Or.inr hx) h_tr
-- returns none iff no possible path
theorem htraverse_correct (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (_ : q₁ ∈ N.State) (hq₂ : q₂ ∈ N.State) (w : List β) (hw : ∀ x ∈ w, x ∈ N.Alphabet)
  (R : Run α β N q₁ w q₂) (Input : List β) (hInput : ∀ x ∈ Input, x ∈ N.Alphabet) :
  (traverse α β N q₁ q₂ w R Input).isNone ↔ ¬ ∃ qf ∈ N.Final, Run α β N q₂ Input qf := by
  induction Input generalizing q₂ w R with
  | nil =>
    -- Base Case: Input is empty []
    grind
  | cons a as ih =>
    -- Inductive Step: Input is a :: as
    constructor
    · -- Direction 1: LHS → RHS (Completeness)
      intro h h_exists
      rcases h_exists with ⟨qf, hqf, R_cons⟩
      cases R_cons with
      | step _ _ qq _ _ h_trans R_rest =>
        -- Transition target must be in State to be found in the sorted state list
        have h_qq_mem : qq ∈ N.State := by
          -- This requires the NFA run invariant: transitions starting from valid
          -- states with valid alphabet symbols only land in N.State.
          have : Run α β N q₂ [a] qq := by
            grind
          have := run_mem N hq₂ (by grind) this -- Input = a::as . so ∀ x ∈ [a], x ∈ N.Alphabet
          exact this
        have h_sort : qq ∈ N.State.sort (· ≤ ·) := by
          rw [Finset.mem_sort]
          exact h_qq_mem
        simp only [_root_.traverse, Option.isNone_iff_eq_none] at h
        rw [traverse_loop_eq_none] at h
        have h_none := h qq h_sort h_trans
        -- 1. Extract alphabet proofs for 'a' and 'as' from 'hInput'
        have ha : a ∈ N.Alphabet := by grind
        have has : ∀ x ∈ as, x ∈ N.Alphabet := fun x hx ↦ hInput x (List.mem_cons_of_mem a hx)
        -- 2. Prove that every symbol in the new prefix (w ++ [a]) is in the Alphabet
        have hw_new : ∀ x ∈ w ++ [a], x ∈ N.Alphabet := by
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hw x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ha
        -- 3. Specialize the induction hypothesis at the state 'qq'
        have ih_spec := ih qq h_qq_mem (w ++ [a]) hw_new (stepF α β N q₂ a qq w q₁ h_trans R) has
        -- 4. Convert 'h_none' (which is = none) into '.isNone = true'
        have h_isNone : (traverse α β N q₁ qq (w ++ [a])
          (stepF α β N q₂ a qq w q₁ h_trans R) as).isNone = true := by
          rw [h_none]
          rfl
        -- 5. Apply the specialized induction hypothesis to get the negation
        have h_not_exists := ih_spec.mp h_isNone
        -- 6. Construct the existential witness and feed it to get False
        exact h_not_exists ⟨qf, hqf, R_rest⟩
    · -- Direction 2: RHS → LHS (Soundness)
      intro h
      unfold _root_.traverse
      rw [traverse_loop_isNone]
      intro qq h_sort h_trans
      rw [ih]
      · grind
      · have : Run α β N q₂ [a] qq := by grind
        exact run_mem N hq₂ (by grind) this
      · grind
      · grind

instance (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (Input : List β) [h_alpha : Decidable (∀ x ∈ Input, x ∈ N.Alphabet)] :
  Decidable (NFAwAcceptsInput α β N Input) :=
  match h_alpha with
  | isTrue hInput =>
    -- If the automatic check succeeds, we use our traverse solver!
    match h_trav : traverse α β N N.startState N.startState [] (Run.nil N.startState) Input with
    | some res =>
      isTrue (by
        unfold NFAwAcceptsInput
        use res.val
        have h_prop := res.property
        exact ⟨h_prop.right, h_prop.left⟩)
    | none =>
      isFalse (by
        unfold NFAwAcceptsInput
        intro h_accepts
        have h_corr := htraverse_correct α β N N.startState N.startState
          N.start_mem N.start_mem [] (by simp) (Run.nil N.startState) Input hInput
        have h_isNone : (traverse α β N N.startState N.startState []
          (Run.nil N.startState) Input).isNone = true := by
          rw [h_trav]
          rfl
        have h_not_exists := h_corr.mp h_isNone
        exact h_not_exists h_accepts)
  | isFalse h_not_alpha =>
    -- If some input symbol is NOT in the alphabet, we reject it
    isFalse (by
      unfold NFAwAcceptsInput
      rintro ⟨qf, hqf, R⟩
      apply h_not_alpha
      exact run_alphabet N R)

namespace Skonger
inductive RunPath (α β : Type) [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) :
  α → List β → List α → α → Prop where
  | nil (q) : RunPath α β N q [] [q] q
  | step (q a q' w path r) :
      N.Transition q a q' →
      RunPath α β N q' w path r →
      RunPath α β N q (a :: w) (q :: path) r

mutual

@[grind, grind ., grind =>]
def traverse_loop (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (w : List β)
  (R : Run α β N q₁ w q₂) (a : β) (as : List β) :
  List α → Option { res : α × List α // RunPath α β N q₂ (a :: as) res.2 res.1 ∧ res.1 ∈ N.Final }
  | [] => none
  | qq :: qqs =>
    if h_trans : N.Transition q₂ a qq then
      let R_next := stepF α β N q₂ a qq w q₁ h_trans R
      match traverse α β N q₁ qq (w ++ [a]) R_next as with
      | some res =>
        -- res.val is a pair: (qf, suffix_path)
        -- res.property verifies that suffix_path is a valid path from `qq` to `qf`
        some ⟨(res.val.1, q₂ :: res.val.2), by
          have h_prop := res.property
          constructor
          · -- Prepend the current state `q₂` to the remaining path
            exact RunPath.step q₂ a qq as res.val.2 res.val.1 h_trans h_prop.left
          · exact h_prop.right⟩
      | none => traverse_loop α β N q₁ q₂ w R a as qqs
    else
      traverse_loop α β N q₁ q₂ w R a as qqs

-- The refactored traverse function returning both final state and computational path
@[grind, grind ., grind =>]
def traverse (α β : Type) [DecidableEq α] [DecidableEq β] [LinearOrder α]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) [∀ q a q', Decidable (N.Transition q a q')]
  (q₁ q₂ : α) (w : List β)
  (R : Run α β N q₁ w q₂) (Input : List β) :
  Option { res : α × List α // RunPath α β N q₂ Input res.2 res.1 ∧ res.1 ∈ N.Final } :=
  match Input with
  | [] =>
    if hq₂ : q₂ ∈ N.Final then
      -- Base case: return the current state and its singleton path list [q₂]
      some ⟨(q₂, [q₂]), ⟨RunPath.nil q₂, hq₂⟩⟩
    else
      none
  | a :: as =>
    traverse_loop α β N q₁ q₂ w R a as (N.State.sort (· ≤ ·))

end

end Skonger

namespace NFA_Examples
private def myNFAw : NonDeterministicFAwithoutEpsilonTrans Nat Nat where
  State := {1,2,3,4}
  Alphabet := {0,1}
  Transition := fun q a q' =>
    match q, a, q' with
    | 1, 0, 1 => True
    | 1, 1, 1 => True
    | 1, 1, 2 => True
    | 2, 0, 3 => True
    | 2, 1, 3 => True
    | 3, 0, 4 => True
    | 3, 1, 4 => True
    | _, _, _ => False
  decidable_transition := by
    intro q a q'
    split <;> infer_instance


  transition_mem := by grind
  transition_alphabet_mem := by grind
  startState := 1
  start_mem := by grind
  Final := {4}
  final_subset := by grind

private theorem myRun : Run ℕ ℕ myNFAw 1 [0, 0, 1, 0, 0] 4 := by
  apply Run.step 1 0 1
  · grind [myNFAw]
  apply Run.step 1 0 1
  · grind [myNFAw]
  apply Run.step 1 1 2
  · grind [myNFAw]
  apply Run.step 2 0 3
  · grind [myNFAw]
  apply Run.step 3 0 4
  · grind [myNFAw]
  apply Run.nil
/- instance : ∀ q a q', Decidable (myNFAw.Transition q a q') :=
  myNFAw.decidable_transition -/

#eval myNFAw.Transition 1 0 1

#eval traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState [] (by apply Run.nil) [0, 0, 1, 0, 0, 0]
private def proof_obj := traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState []
  (by apply Run.nil) [0, 0, 1, 0, 0]
#eval proof_obj -- evaluates to some 4
#eval proof_obj.get (by decide_cbv) -- how to

#eval NFAwAcceptsInput ℕ ℕ myNFAw [0, 0, 1, 0, 0, 0]
#reduce NFAwAcceptsInput ℕ ℕ myNFAw [0, 0, 1, 0, 0, 0]
#eval NFAwAcceptsInput ℕ ℕ myNFAw [0, 0, 1, 0, 0]
#eval NFAwAcceptsInput ℕ ℕ myNFAw [0, 0, 1, 0, 0, 0, 0, 1, 0, 1]
#eval NFAwAcceptsInput ℕ ℕ myNFAw [1, 0, 0]
#check NFAwAcceptsInput ℕ ℕ myNFAw [1, 0, 0]

#eval Skonger.traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState
  [] (by apply Run.nil) [0, 0, 1, 0, 1]


#check traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState [] (by apply Run.nil) [0, 0, 1, 0, 1]
#eval traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState [] (by apply Run.nil) [0, 0, 1, 0, 1]
#reduce traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState [] (by apply Run.nil) [0, 0, 1, 0, 1]

def gog := traverse ℕ ℕ myNFAw myNFAw.startState myNFAw.startState [] (by apply Run.nil) [0, 0, 1, 0, 1]
def fog := gog.get (by decide_cbv)
--#eval fog.property
#check fog.property
#check fog.val
#reduce fog.property
end NFA_Examples

#print traverse
