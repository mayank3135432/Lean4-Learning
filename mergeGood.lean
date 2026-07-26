import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

@[grind cases]
inductive isSorted : List ℕ → Prop
  | nil : isSorted []
  | singleton (x : ℕ) : isSorted [x]
  | step (x y : ℕ) (l : List ℕ) (hxy: x ≤ y)
      (tail_sorted: isSorted (y :: l)) : isSorted (x :: y :: l)


def myvar : isSorted [1,2,3,4] := by
  apply isSorted.step 1 2
  simp
  apply isSorted.step 2 3
  simp
  apply isSorted.step 3 4
  simp
  apply isSorted.singleton 4

#check myvar
#print myvar




@[grind, simp]
def h_l (a : List ℕ) : List ℕ :=
  a.take ((a.length + 1) / 2)
@[grind, simp]
def h_r (a : List ℕ) : List ℕ :=
  a.drop ((a.length + 1) / 2)

@[grind .]
theorem tail_sorted (arr : List ℕ) : isSorted arr → isSorted (arr.tail) := by
  intro harr
  induction harr
  · simp only [List.tail_nil]
    exact isSorted.nil
  · simp only [List.tail_cons]
    exact isSorted.nil
  · grind

#check List.tail
#eval [3,2,5,1].tail
#eval h_l [6,3,2,5,1]
#eval [3].tail
def emlis : List ℕ := []
#eval emlis.tail

@[grind, simp]
def merge (la : List ℕ) (lb : List ℕ) : List ℕ :=
  match la, lb with
  | [], _ => lb
  | _, [] => la
  | a :: as, b :: bs =>
    if a ≤ b then
      a :: merge as (b :: bs) -- 'as' is shorter than 'a::as'
    else
      b :: merge (a :: as) bs -- 'bs' is shorter than 'b::bs'

@[grind .]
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
    grind -- magic !


@[grind, simp]
def ms (l : List ℕ) : List ℕ :=
  if l.length < 2 then l
  else merge (ms (h_l l)) (ms (h_r l))
  termination_by l.length
  decreasing_by
    · unfold h_l
      simp
      grind
    unfold h_r
    simp
    grind

#eval ms [3,8,1]

example (n : ℕ) (hn : n < 2) : n = 0 ∨ n = 1 := by
  grind

example (a b c : ℕ) (ds : List ℕ) : (a :: b :: c :: ds).length = 3 + ds.length := by
  --exact Nat.lt_of_sub_eq_succ rfl
  refine (Nat.sub_eq_iff_eq_add' ?_).mp rfl ; exact Nat.le_of_ble_eq_true rfl

theorem merge_sorted (la lb : List ℕ) (ih2 : isSorted la)
  (ih1 : isSorted lb) : isSorted (merge la lb) := by
  fun_induction merge
  · exact ih1
  · exact ih2
  · rename_i a as b bs h ih
    have := tail_sorted (a :: as) ih2
    simp only [List.tail_cons] at this
    have := ih this ih1
    have t2t := isSorted.step a ((merge as (b :: bs)).head
      (by grind)) (merge as (b :: bs)).tail (by grind /- HOW -/ )
    simp only [List.cons_head_tail] at t2t
    apply t2t
    exact this
  · rename_i a as b bs h ih
    simp only [not_le] at h
    have := tail_sorted (b :: bs) ih1
    simp only [List.tail_cons] at this
    have := ih ih2 this
    have t2t := isSorted.step b ((merge (a :: as) bs).head
      (by grind)) (merge (a :: as) bs).tail (by grind)
    simp only [List.cons_head_tail] at t2t
    apply t2t
    exact this

#check List.cons.injEq


theorem hmsSorted (l : List ℕ) : isSorted (ms l) := by
  fun_induction ms
  · rename_i x hx
    have : x.length = 0 ∨ x.length = 1 := by
      grind
    apply Or.elim this
    · intro h
      have : x = [] := by grind
      rw [this]
      exact isSorted.nil
    · intro h
      have : ∃ c : ℕ, x = c :: [] := by
        use x.head (by grind)
        cases x
        · grind
        · grind
      rcases this with ⟨w, hw⟩
      rw [hw]
      exact isSorted.singleton w
  · rename_i x h ih2 ih1
    -- gotta abstract / generalize to get lemma
    -- but this still WORKS after generaliisation. no recovery needed
    exact merge_sorted (ms (h_l x)) (ms (h_r x)) ih2 ih1

theorem mergeMem (la lb : List ℕ) (x : ℕ) : x ∈ la ∨ x ∈ lb ↔ x ∈ merge la lb := by
  fun_induction merge <;> grind -- WHOA MAGIC !!!

#check Nat.even_add


theorem halfMem (l : List ℕ) : ∀ x ∈ l, x ∈ (h_l l) ∨ x ∈ (h_r l) := by
  intro x hx
  by_contra
  simp only [h_l, h_r, not_or] at this
  have h : l.idxOf x < l.length := by
    grind
  rw [←List.idxOf_eq_length_iff] at this
  simp at this
  -- Split into cases based on whether x is in the left half or not.
  by_cases h_left : x ∈ List.take ((l.length + 1) / 2) l;
  · grind;
  · rw [ ← List.take_append_drop ( ( l.length + 1 ) / 2 ) l, List.mem_append ] at hx ; aesop

theorem msIsPern (l : List ℕ) : ∀ x ∈ l, x ∈ (ms l) := by
  intro x hx
  fun_induction ms
  · exact hx
  · rename_i lx h ih2 ih1
    have := halfMem lx x hx
    apply Or.elim this
    · intro hlx
      rw [←mergeMem]
      grind -- yay
    · intro hh
      rw [←mergeMem]
      grind
