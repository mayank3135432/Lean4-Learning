-- Fully HandMade Yayy
set_option relaxedAutoImplicit true


inductive isSorted : List Nat → Prop where
  | trivial : isSorted []
  | carry {a as} : isSorted as → (∀ x ∈ as, a ≤ x) → isSorted (a :: as)

def isPerm (l₁ : List Nat) (l₂ : List Nat) : Prop := ∀ x, x ∈ l₁ ↔ x ∈ l₂

theorem isPerm_trans : isPerm la lb → isPerm lb lc → isPerm la lc := by
  simp [isPerm]
  intro hab hbc x
  constructor <;> grind


theorem isSorted.rev_carry : isSorted (a :: as) → isSorted as := by
  intro hs
  cases hs
  rename_i has h
  exact has

theorem isSorted_append : isSorted (la ++ lb) → isSorted lb := by
  intro hab
  induction la
  · simp at hab
    exact hab
  · rename_i x xs ih
    exact ih (isSorted.rev_carry hab)

def pm (l : List Nat) (hl : l ≠ []) : (List Nat) × (Nat) :=
  (l.erase (l.max hl), l.max hl)

partial def BS' : (List Nat) × (List Nat) → (List Nat) × (List Nat)
  | ([], l) => ([], l)
  | (u :: us, s) =>
    let (l, m) := pm (u :: us) (by simp)
    BS' (l, (m :: s))

#check List.length_erase
#check List.max_mem

-- idk, Selection Sort
def BS (u : List Nat) (s : List Nat) : (List Nat) × (List Nat) :=
  match u with
  | [] => ([], s)
  | x :: us =>
    let LM := pm (x :: us) (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
    have : LM.1.length < (x :: us).length := by simp [LM, pm, List.max_mem]
    BS LM.1 (LM.2 :: s)
  termination_by u.length
  decreasing_by
    exact this

#eval BS' ([3,2,4,1], [8,9])
#eval BS [3,2,4,1] [8,9]
#eval BS [3,8,2,9,4,1] []
#check List.le_max_of_mem

#check List.mem_of_mem_erase

def Selecton_Sort (l : List Nat) : List Nat := (BS l [] ).snd



theorem lemma_BS_sorted (hS : isSorted S) (hUS : ∀ u ∈ U, ∀ s ∈ S, u ≤ s) : isSorted ((BS U S).1 ++ (BS U S).2) := by
  fun_induction BS
  · simp [hS]
  · rename_i s x us LM this ih1
    apply ih1
    · simp [LM, pm]
      apply isSorted.carry hS
      have := hUS ((x :: us).max (by simp)) (by simp [List.max_mem])
      exact this
    · simp [LM, pm]
      intro u hu
      have hu_weak := List.mem_of_mem_erase hu
      constructor
      · exact List.le_max_of_mem hu_weak
      · exact hUS u hu_weak
#check List.mem_erase_of_ne
theorem lemma_beehive (hmelem : me ∈ (x :: us)) : isPerm (x :: (us ++ s)) ((x :: us).erase me ++ me :: s) := by
  unfold isPerm
  intro n
  constructor
  · simp
    intro hnx
    cases hnx
    · rename_i h
      by_cases hme : n = me
      · simp [hme]
      · have := List.mem_erase_of_ne hme (l := (x :: us)).mpr
        rw [h] at this
        rw [h]
        simp [this]
    rename_i h
    cases h
    · rename_i h
      by_cases hme : n = me
      · simp [hme]
      · have := List.mem_erase_of_ne hme (l := (x :: us)).mpr (by simp [h])
        simp [this]
    · rename_i h
      simp [h]
  · simp
    intro hnx
    grind

theorem lemma_BS_perma : isPerm (U ++ S) ((BS U S).1 ++ (BS U S).2) := by
  fun_induction BS
  · simp [isPerm]
  · rename_i s x us LM h₁ ih1
    have : isPerm (x :: us ++ s) (LM.fst ++ LM.snd :: s) := by
      simp [LM, pm]
      simp [lemma_beehive, List.max_mem]
    apply isPerm_trans this ih1

/-
theorem Selection_Sort_correctness : ∀ l, (isSorted (Selecton_Sort l)) ∧ isPerm l (Selecton_Sort l) := by
  intro lis
  constructor
  · simp [Selecton_Sort]
    induction lis
    · simp [BS]
      exact isSorted.trivial
    · rename_i a as ih
      simp [BS, pm]
       -/

#check @lemma_BS_sorted

theorem lemma_BS' : x ∈ (BS U S).snd → x ∈ U ∨ x ∈ S := by
  intro hx
  fun_induction BS
  · rename_i S
    grind
  · rename_i s S X US LM th₁
    have t₂ := th₁ hx
    simp [US, pm] at t₂
    cases t₂ <;> grind

theorem lemma_BS : x ∈ U ∨ x ∈ S → x ∈ (BS U S).snd := by
  intro hUS
  fun_induction BS
  · grind
  · rename_i S s X us LM ht₁
    simp [us, pm]
    simp [us, pm] at LM
    simp [us, pm] at ht₁
    apply ht₁
    cases hUS
    · rename_i hUS
      simp at hUS
      cases hUS
      · rename_i hUS
        rw [hUS]
        by_cases hs : s = (s :: X).max (by grind)
        · grind
        · left
          grind
      · grind
    · grind

theorem Selection_Sort_correctness_not_yet : ∀ l, (isSorted (Selecton_Sort l)) ∧ isPerm l (Selecton_Sort l) := by
  intro lis
  --have := @lemma_BS_sorted [] lis isSorted.trivial (by grind)
  constructor
  · simp [Selecton_Sort]
    exact isSorted_append (@lemma_BS_sorted [] lis isSorted.trivial (by grind))
  · unfold isPerm
    intro x
    constructor
    · unfold Selecton_Sort
      intro hx
      induction lis
      · simp at hx
      · rename_i a as ih
        by_cases hxa : x = a
        · grind [lemma_BS]
        · --have : x ∈ as := by grind
          have := ih (by grind)
          simp only [BS, pm]
          apply lemma_BS
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          grind
    · unfold Selecton_Sort
      intro hx
      induction lis
      · grind [BS]
      · rename_i a as ih
        have := lemma_BS' hx
        grind

#print axioms Selection_Sort_correctness_not_yet
#print Selection_Sort_correctness_not_yet
#check List.perm_cons_erase


theorem permutation_erase_append {lis U S : List Nat} (hu : u ∈ U) : lis.Perm (U ++ S) → lis.Perm ((U.erase u) ++ u :: S) := by
  grind

theorem lemma_isot {lis U S : List Nat} : lis.Perm (U ++ S) → lis.Perm (BS U S).snd := by
  intro hlis
  fun_induction BS
  · grind
  · rename_i S x US LM ht₁ ih
    apply ih
    simp [LM, pm]
    apply permutation_erase_append
    apply List.max_mem
    exact hlis



theorem Selection_Sort_correctness : ∀ l, (isSorted (Selecton_Sort l)) ∧ l.Perm (Selecton_Sort l) := by
  intro lis
  --have := @lemma_BS_sorted [] lis isSorted.trivial (by grind)
  constructor
  · simp [Selecton_Sort]
    exact isSorted_append (@lemma_BS_sorted [] lis isSorted.trivial (by grind))
  · --simp [List.Perm]
    unfold Selecton_Sort
    induction lis
    · grind [BS]
    · rename_i a as a_ih
      simp [BS, pm]
      apply lemma_isot
      grind
