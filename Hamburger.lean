import Hammer

example : True := by
  simp_all only

@[grind, simp]
def findCandidate :
    List Nat → Option Nat → Nat → Option Nat
| [], cand, _ => cand
| x :: xs, _, 0 =>
    findCandidate xs (some x) 1
| x :: xs, some cand, count + 1 =>
    if x = cand then
      findCandidate xs (some cand) (count + 2)
    else
      findCandidate xs (some cand) count
| x :: xs, none, _ =>
    findCandidate xs (some x) 1

@[grind, simp]
def countOcc (target : Nat) : List Nat → Nat
| [] => 0
| x :: xs =>
    (if x = target then 1 else 0) + countOcc target xs

@[grind, simp]
def majorityElement (nums : List Nat) : Option Nat :=
  match findCandidate nums none 0 with
  | none => none
  | some cand =>
      if countOcc cand nums > nums.length / 2 then
        some cand
      else
        none

@[grind =, simp]
theorem countOcc_eq_count (target : Nat) (xs : List Nat) :
    countOcc target xs = xs.count target := by
  induction xs with
  | nil =>
        --grind
        simp_all only [countOcc, List.count_nil]
  | cons x xs ih =>
      --grind
      simp_all only [countOcc]
      split
      next h =>
        subst h
        simp_all only [List.count_cons_self]
        apply Nat.add_comm
      next h => simp_all only [Nat.zero_add, ne_eq, not_false_eq_true, List.count_cons_of_ne]

@[grind, simp]
def stateCount (m : Nat) : Option Nat → Nat → Nat
| none, _ => 0
| some cand, count =>
    if cand = m then count else 0

@[grind ., simp]
theorem hmaj (nums : List Nat) (m : Nat)
    (h : majorityElement nums = some m) :
    nums.count m > nums.length / 2 := by
    unfold majorityElement at h
    cases hfc : findCandidate nums none 0 with
    | none =>
        -- grind
        simp_all only [reduceCtorEq]
    | some cand =>
        -- grind
        simp_all only [countOcc_eq_count, gt_iff_lt, Option.ite_none_right_eq_some, Option.some.injEq]
        obtain ⟨left, right⟩ := h
        subst right
        simp_all only
@[grind ., grind →, simp]
theorem findCandidate_complete_aux
    (nums : List Nat)
    (cand : Option Nat)
    (count : Nat)
    (m : Nat)
    (h :
      countOcc m nums + stateCount m cand count >
      (nums.length + count) / 2) :
    findCandidate nums cand count = some m := by
    induction nums generalizing cand count with
    | nil =>
        simp_all only [countOcc, stateCount, Nat.zero_add, List.length_nil, gt_iff_lt, findCandidate]
        split at h
        next x x_1 => simp_all only [Nat.not_lt_zero]
        next x x_1 cand =>
          split at h
          next h_1 =>
            subst h_1
            simp_all only
          next h_1 => simp_all only [Nat.not_lt_zero]
    | cons x xs ih =>
        cases count with
        | zero =>
            --grind falied, hammer worked
            simp_all only [countOcc_eq_count, stateCount, gt_iff_lt, countOcc, List.length_cons, Nat.add_zero,
              findCandidate]
            split at h
            next h_1 =>
              split at h
              next x_1 x_2 =>
                subst h_1
                simp_all only [Nat.add_zero]
                grind only [#f8aa]
              next x_1 x_2 cand =>
                split at h
                next h_2 =>
                  subst h_1 h_2
                  simp_all only [Nat.add_zero]
                  grind only [#bde3]
                next h_2 =>
                  subst h_1
                  simp_all only [Nat.add_zero]
                  grind only [#f8aa]
            next h_1 =>
              split at h
              next x_1 x_2 => simp_all only [Nat.zero_add, Nat.add_zero, ↓reduceIte]
              next x_1 x_2 cand =>
                split at h
                next h_2 =>
                  subst h_2
                  simp_all only [Nat.zero_add, Nat.add_zero, ↓reduceIte]
                next h_2 => simp_all only [Nat.zero_add, Nat.add_zero, ↓reduceIte]


        | succ count =>
            cases cand with
            | none =>
                simp_all only [countOcc_eq_count, stateCount, gt_iff_lt, countOcc, Nat.add_zero, List.length_cons,
                  findCandidate]
                split at h
                next h_1 =>
                  subst h_1
                  grind only [#f8aa]
                next h_1 =>
                  simp_all only [Nat.zero_add]
                  grind only [#dbb3]
            | some cand =>
                simp_all only [countOcc_eq_count, stateCount, gt_iff_lt, countOcc, List.length_cons, findCandidate]
                split
                next h_1 =>
                  subst h_1
                  split at h
                  next h_1 =>
                    subst h_1
                    grind only [#f8aa]
                  next h_1 =>
                    simp_all only [Nat.zero_add, Nat.add_zero]
                    grind only [Nat.lt_iff_le_and_ne, #dbb3]
                next h_1 =>
                  split at h
                  next h_2 =>
                    split at h
                    next h_3 =>
                      subst h_2 h_3
                      simp_all only [not_true_eq_false]
                    next h_3 =>
                      subst h_2
                      simp_all only [Nat.add_zero]
                      grind only [#f8aa]
                  next h_2 =>
                    split at h
                    next h_3 =>
                      subst h_3
                      simp_all only [not_false_eq_true, Nat.zero_add]
                      grind only [#bde3]
                    next h_3 =>
                      simp_all only [Nat.zero_add, Nat.add_zero]
                      grind only [#dbb3]

@[grind ., grind →, simp]
theorem findCandidate_complete
    (nums : List Nat) (m : Nat)
    (h : nums.count m > nums.length / 2) :
    findCandidate nums none 0 = some m := by
    --unfold findCandidate
    cases nums with
    | nil =>
        grind
    | cons x xs =>
        simp_all only [List.length_cons, gt_iff_lt, findCandidate]
        grind only [= List.count_cons, findCandidate_complete_aux, countOcc_eq_count, stateCount]

theorem majority_complete
    (nums : List Nat) (m : Nat)
    (h : nums.count m > nums.length / 2) :
    majorityElement nums = some m := by
    -- hammer ftw !

    simp_all only [gt_iff_lt, majorityElement, countOcc_eq_count]
    split
    next x heq =>
      simp_all only [reduceCtorEq]
      grind only [→ findCandidate_complete]
    next x cand heq =>
      simp_all only [Option.ite_none_right_eq_some, Option.some.injEq]
      apply And.intro
      · grind only [→ findCandidate_complete]
      · grind only [→ findCandidate_complete]
