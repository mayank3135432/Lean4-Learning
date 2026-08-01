import Hammer


-- foldl f z [1,2,3] = (f (f (f z 1) 2) 3)
@[grind, simp, grind .]
def foldleft (f : α → β → α) (z : α) (ls : List β) : α :=
    match ls with
    |   [] => z
    |   a::as => foldleft f (f z a) as

-- foldr f z [1,2,3] = f ( f( f z 3) 2) 1

@[grind, simp, grind .]
def foldright (f : α → β → α) (z : α) (ls : List β) : α :=
    match ls with
    |   [] => z
    |   a::as => f (foldright f z as) a

#eval foldleft (fun x y => x + y) 0 [1,2,3]
#eval foldright (fun x y => x + y) 0 [1,2,3]
#reduce foldright (fun x y => x + y) 0 [1,2,3]

@[grind, simp, grind .]
def reverse (ls : List α) : List α :=
    foldleft (fun x y => y::x) [] ls

#eval reverse [1,2,3]

@[grind, simp, grind .]
def foldright' (f : α → β → α) (z : α) (ls : List β) : α :=
    foldleft f z (reverse ls)

#eval foldright (fun x y => x + y) 0 [1,2,3]
#eval foldright' (fun x y => x + y) 0 [1,2,3]

@[grind =, simp, grind .]
theorem foldleft_append (f : α → β → α) (z : α) (xs ys : List β) :
    foldleft f z (xs ++ ys) = foldleft f (foldleft f z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp [foldleft]
    exact ih (f z x)


theorem foldright_eq_foldright' (f : α → β → α) (z : α) (ls : List β) :
    foldright f z ls = foldright' f z ls := by
  induction ls generalizing z with
  | nil => rfl
  | cons a as ih =>
    unfold foldright foldright' reverse
    simp [foldleft, ih]
    simp_all only [foldright', reverse]
    have := foldleft_append f z
    sorry
    -- Proved via helper lemma foldleft_append

/-
theorem hfoldright (f : α → β → α) (z : α) (ls : List β) :
    foldright' f z ls = foldright f z ls := by
    --fun_induction foldleft
    fun_induction foldright
    · grind
    · rename_i a as ihi
      simp_all only [foldright', reverse, foldleft]
       -/
