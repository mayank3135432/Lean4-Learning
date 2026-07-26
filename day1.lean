/- For any binary operator ∙ with (x∙y)∙y=x and y∙(y∙x)=x, we havex∙y=y∙x.

Try to prove this!

In Lean, the binary operator is represented as a normal function f : α → α → α. -/

universe u

structure is_magical {α : Type u} (f : α → α → α) where
  (left : ∀ x y, f (f x y) y = x)
  (right : ∀ x y, f y (f y x) = x)

def is_commutative (α : Type u) (f : α → α → α) : Prop := ∀ a b : α, f a b = f b a

#check congrArg
#check congr
theorem magic_is_comm {α : Type u} (f : α → α → α) (hf : is_magical f) :
  is_commutative α f := by
    unfold is_commutative
    intro a b
    have hfl := hf.left a b
    have hfr := hf.right a b
    have foo := fun x => f x b
    have := congrArg (fun x => f x b) hfr ; simp at this
    sorry
    