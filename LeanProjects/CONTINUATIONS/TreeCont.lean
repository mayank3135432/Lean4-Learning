import LeanProjects.CONTINUATIONS.Continue
set_option relaxedAutoImplicit true

namespace basic_cont

inductive Tree where
  | branch : Nat → Tree → Tree → Tree
  | leaf : Nat → Tree


-- sum up leaf values of tree
def Tree.leafsum (t : Tree) : Nat := match t with
  | .leaf n => n
  | .branch _ tl tr => tl.leafsum + tr.leafsum

def contsum : Tree → (Nat → Nat) → Nat := fun t k => match t with
  | .leaf n => k n
  | .branch _ tl tr =>
      contsum tl (fun w => contsum tr (fun v => k (v + w)) )

def not4sum : Tree → (Nat → Nat) → Nat := fun t k => match t with
  | .leaf n => if n ≠ 4 then k n else 1000
  | .branch _ tl tr =>
      not4sum tl (fun w => not4sum tr (fun v => k (v + w)) )

namespace Examples

-- Example 1: A single leaf containing the number 5
def ex1 : Tree :=
  Tree.leaf 5

-- Example 2: A simple branch with two leaves (3 and 7)
def ex2 : Tree :=
  Tree.branch 1 (Tree.leaf 3) (Tree.leaf 7)

-- Example 3: A deeper tree with nested branches
def ex3 : Tree :=
  Tree.branch 0
    (Tree.leaf 1)
    (Tree.branch 0
      (Tree.leaf 2)
      (Tree.branch 0 (Tree.leaf 3) (Tree.leaf 4)))

#eval ex3.leafsum
#eval contsum ex3 id
#eval not4sum ex3 id

end Examples

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fib_k : Nat → (Nat → Nat) → Nat
  | 0, k => k 0
  | 1, k => k 1
  | n + 2, k =>
      fib_k (n + 1) (fun v => fib_k n (fun w => k (w + v)))

#eval fib 7
#eval fib_k 7 (fun v => v) = fib 7
#guard fib_k 7 (fun v => v) = fib 7
#guard fib_k 10 (fun v => v) = fib 10

end basic_cont

namespace MonadicCont


inductive Tree where
  | branch : Nat → Tree → Tree → Tree
  | leaf : Nat → Tree
deriving DecidableEq, Repr

-- sum up leaf values of tree
def leafsum (t : Tree) : Nat := match t with
  | .leaf n => n
  | .branch _ tl tr => leafsum tl + leafsum tr

def leafsum_k : Tree → Cont Nat Nat
  | .leaf n => do pure n
  | .branch _ tl tr => do
      let lr ← leafsum_k tr
      let ll ← leafsum_k tl
      pure (ll + lr)

def ex3 : Tree :=
  Tree.branch 0
    (Tree.leaf 1)
    (Tree.branch 0
      (Tree.leaf 2)
      (Tree.branch 0 (Tree.leaf 3) (Tree.leaf 4)))

#eval leafsum_k ex3 (fun v => v)
#check foo
theorem leafsum_and_leafsum {k} : leafsum_k root k = k (leafsum root) := by
  fun_induction leafsum root generalizing k
  · rename_i n
    rfl
  · rename_i a tl tr ihl ihr
    simp [leafsum_k, bind, pure]
    rw [ihr, ihl]

theorem leafsum_eq_leafsum : leafsum_k root id = leafsum root :=
  leafsum_and_leafsum


def not4sum_k : Tree → Cont Nat Nat
  | .leaf n =>
      if n ≠ 4 then do pure n
      else fun _ => 1000
  | .branch _ tl tr => do
      let lr ← not4sum_k tr
      let ll ← not4sum_k tl
      pure (ll + lr)


def not4sum_k' : Tree → Cont Nat Nat
  | .leaf n =>
      if n ≠ 4 then do pure n
      else fun _ => 1000
  | .branch _ tl tr => do
      let ll ← not4sum_k' tl
      let lr ← not4sum_k' tr
      pure (ll + lr)

#eval not4sum_k ex3 id
#eval not4sum_k (.leaf 4) id

def Tree.has_at_leaf : Tree → Nat → Prop
  | .leaf n, m => m = n
  | .branch _ tl tr, m => tl.has_at_leaf m ∨ tr.has_at_leaf m

theorem not4sum_k_const1000 : not4sum_k t (fun _ => 1000) = 1000 := by
  induction t
  · rename_i n tl tr ihl ihr
    simp [not4sum_k, pure, bind, ihl, ihr]
  · rename_i n
    by_cases hn : n = 4
    simp [not4sum_k, hn]
    simp [not4sum_k, pure, hn]



theorem hhh : root.has_at_leaf 4 → not4sum_k root k = 1000 := by
  intro h
  induction root generalizing k with
    | leaf n =>
        cases h
        simp [not4sum_k]
    | branch a tl tr ihl ihr =>
        cases h
        · rename_i h
          simp [not4sum_k, bind, pure]
          simp [ihl, h]
          apply not4sum_k_const1000
        · rename_i h
          simp [not4sum_k, bind, pure]
          rw [ihr]
          exact h


#check callCC (fun fk : (Nat → Cont Nat Nat) => fk 0)
#eval callCC (fun fk : (Nat → Cont Nat Nat) => leafsum_k ex3) id

def leafsum_k' (t : Tree) : Cont Nat Nat :=
  callCC (fun k : (Nat → Cont Nat Nat) =>
    match t with
      | .leaf n => do pure n
      | .branch _ tl tr => do
          let lr ← leafsum_k' tr
          let ll ← leafsum_k' tl
          pure (lr + ll)
  )
#eval leafsum_k' ex3 id


def not4sum_k'' (t : Tree) : Cont Nat Nat :=
  callCC (fun k : (Nat → Cont Nat Nat) =>
    match t with
      | .leaf n => if n ≠ 4 then do pure n else k 1000
      | .branch _ tl tr => do
          let lr ← not4sum_k'' tr
          let ll ← not4sum_k'' tl
          pure (lr + ll)
  )
#eval not4sum_k'' ex3 id
#eval not4sum_k ex3 id
#eval not4sum_k'' ex3 (fun v => 2*v)

/-
/-
theorem not4sum_and_not4sum''
  (ihl : not4sum_k tl = not4sum_k'' tl) (ihr : not4sum_k tr = not4sum_k'' tr) :
  not4sum_k (.branch x tl tr) = not4sum_k'' (.branch x tl tr) := by
    unfold not4sum_k
    unfold not4sum_k''
    unfold callCC
    simp [pure, bind, ]
    rw [ihl, ihr]
    grind -/
/- theorem not4sum_and_not4sum'' (ht : ∀ n, t ≠ .leaf n) : not4sum_k t = not4sum_k'' t := by
  induction t
  · rename_i x tl tr ihl ihr
     -/

 -/
/- theorem not4sum_eq_not4sum'' : ∀ t, not4sum_k t = not4sum_k'' t := by
  intro t
  induction t
  · rename_i x tl tr ihl ihr
    unfold not4sum_k
    unfold not4sum_k''
    unfold callCC
    simp [pure, bind, ]
    rw [ihl, ihr]
    grind
  · simp [not4sum_k, not4sum_k'', pure]
    unfold callCC
    rename_i a
    by_cases ha : a = 4
    · simp [ha] -/
/-
theorem not4sum_eq_not4sum'' : ∀ t, not4sum_k t = not4sum_k'' t id := by
  intro t
  induction t
  · rename_i x tl tr ihl ihr
    unfold not4sum_k
    unfold not4sum_k''
    unfold callCC
    simp [pure, bind, ]

    sorry
  · simp [not4sum_k, not4sum_k'', pure]
    unfold callCC
    rename_i a
    by_cases ha : a = 4 <;> simp [ha] -/
end MonadicCont
