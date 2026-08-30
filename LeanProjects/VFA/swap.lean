--import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Basic
@[grind]
def maybe_swap (al: List Nat) : List Nat :=
    match al with
    | [] => []
    | _ :: [] => al
    | a :: b :: cs => if a ≤ b then al else b :: a :: cs

#eval maybe_swap []
#eval maybe_swap [3,2,4,3]

example : maybe_swap [3,2,4,3] = [2, 3, 4, 3] := by decide

@[grind]
theorem maybe_swap_idem (l : List Nat) : maybe_swap (maybe_swap l) = maybe_swap l := by
    unfold maybe_swap
    grind

@[grind]
inductive Permutation {A : Type} : List A -> List A -> Prop where
| perm_nil : Permutation [] []
| perm_skip : ∀ (x : A) (l l' : List A),
            Permutation l l' ->
            Permutation (x :: l) (x :: l')
| perm_swap : ∀ (x y : A) (l : List A),
            Permutation (y :: x :: l) (x :: y :: l)
| perm_trans : ∀ l l' l'' : List A,
                Permutation l l' ->
                Permutation l' l'' ->
                Permutation l l''

/-
1. If Permutation al bl, then length al = length bl.
2. If Permutation al bl, then Permutation bl al.
3. [1;1] is NOT a permutation of [1;2].
4. [1;2;3;4] IS a permutation of [3;4;2;1].
-/
@[grind .]
theorem PermRefl {α : Type} (l : List α) : Permutation l l := by
    induction l <;> grind


theorem Perm_then_empty {α : Type} :
    ∀ l la : List α, Permutation (la : List α) l → la = [] → l = [] := by
    intro l la h ha
    induction h <;> grind

@[grind .]
theorem PermEqualLength {α : Type} (al bl : List α) (h : Permutation al bl) : al.length = bl.length := by
    induction h <;> grind

theorem PermSymm {α : Type} (la lb : List α) : Permutation la lb → Permutation lb la := by
    intro h
    induction h <;> grind


theorem Perm_Sing_then_eq {α : Type} (a b : α) : Permutation [a] [b] → a = b := by
    have h_ind : ∀ l₁ l₂ : List α, Permutation l₁ l₂ → l₁.length = 1 → l₂.length = 1 → l₁ = l₂ := by
      intro l₁ l₂ h_perm
      induction h_perm with
      | perm_nil => simp
      | perm_skip x _ _ ih => intro h₁ h₂; simp at h₁ h₂; simp [h₁, h₂]
      | perm_swap x y l => simp
      | perm_trans l l' l'' _ _ ih₁ ih₂ =>
        intro h₁ h₂
        have h₃ : l'.length = 1 := by
          have := PermEqualLength l l' ‹_›
          omega
        exact (ih₁ h₁ h₃).symm ▸ ih₂ h₃ h₂
    intro h
    have := h_ind _ _ h (by simp) (by simp)
    simp only [List.cons.injEq, and_true] at this
    exact this

example {α : Type} (al bl : List α) (h : Permutation al bl) : al.length = bl.length := by
    unfold List.length
    induction al
    induction bl
    simp
    rename_i head tail tail_ih

    sorry
    rename_i head tail tail_ih
    induction bl
    sorry
    rename_i headb tailb tail_ihb

    sorry



example (la lb : List α) (a b : α) : a::la = b::lb → a = b := by
    intro hh
    exact List.head_eq_of_cons_eq hh

#check List.head_eq_of_cons_eq
