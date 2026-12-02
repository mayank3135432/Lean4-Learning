theorem non_descent : ∀ f : Nat → Nat, ¬ ¬ ∃ n, f n ≤ f (n + 1) := by
  intro f
  intro hn
  have h := hn
  simp at h

  have : ∀ n, f n + n ≤ f 0 := by
    intro x
    induction x
    · simp only [Nat.add_zero, Std.le_refl]
    · rename_i n ih
      specialize h n
      have : f (n + 1) ≤ f n - 1 := by omega
      have : f (n + 1) + (n + 1) ≤ f n + n := by omega
      have : f (n + 1) + (n + 1) ≤ f 0 := by omega
      exact this
  specialize this (f 0 + 1)
  omega

#print axioms non_descent




def nu := 5
#check 5

#check ["hello", "jj"]

#check List
#check List (Nat × String)

universe u

#check List (List (Type u))

def nthElementOfList (arr : List Nat) (num : Nat) : Option Nat :=
  match arr, num with
    | [], _ => none
    | x :: _, 1 => some x
    | _ :: xs, k => nthElementOfList xs (k - 1)

#eval nthElementOfList [3, 4, 5] 2

def maxElementInList'' : List Nat → Option Nat
  | [] => none
  | [x] => some x
  | x :: xs => max x (maxElementInList'' xs)

#eval maxElementInList'' [2, 3234, 13246]

def maxElementInList (arr : List Nat) (harr : arr ≠ []) : Nat :=
  match arr with
    -- | [x] => x
    | x :: xs => if h : xs = [] then x
      else max x (maxElementInList xs h)

#eval maxElementInList [3, 5, 6] (by simp)

-- For all x in arr, maxElementInList arr is >= x

theorem poofOfMaxElement (li : List Nat) (hli : li ≠ []) :
    ∀ x ∈ li, maxElementInList li hli ≥ x := by
  induction li with
  | nil => exact absurd rfl hli
  | cons y ys ih =>
    intro x hx
    rw [maxElementInList]
    split
    · -- case ys = []: the list is [y], so x = y
      rename_i h
      subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · -- case ys ≠ []: the result is max y (maxElementInList ys h)
      rename_i h
      have hm := List.mem_cons.mp hx
      rcases hm with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h x hmem) (Nat.le_max_right _ _)

theorem proofOfMaxElement (li : List Nat) (hli : li ≠ []) : ∀ x ∈ li, maxElementInList li hli ≥ x := by
  intro n
  intro h1
  induction li
  · simp at h1
  · rename_i x xs ih
    simp [maxElementInList]
    by_cases c1 : xs = []
    · simp [c1]
      rw [c1] at h1
      simp at h1
      omega

    · simp [c1]
      have := ih c1
      by_cases c2 : n = x
      · rw [c2]
        omega

      · simp [c2] at h1
        specialize this h1
        omega

#check String

#check Type
#check Type 1
#check Type 2

 -- ((ab)c)d
 -- a (b c)
--#check ["hello", 4, "kiko"]

#check (4, "hello")
