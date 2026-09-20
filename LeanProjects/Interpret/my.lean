import LeanProjects.ARS.ARS
inductive Term : Type where
|   const (n : Nat)
|   plus : Term → Term → Term
deriving DecidableEq, Repr

/- def RedAdd : Term → Term := fun t₁ t₂ =>
    match t₁, t₂ with
    |   .PlusExp (.NumCons n₁) (.NumCons n₂), .NumCons (n₁ + n₁) => True  -/

inductive Term.Rewrite : Term → Term → Prop where
|   Addition {n₁ n₂ : Nat} :
        Term.Rewrite (Term.plus (Term.const n₁) (Term.const n₂)) (Term.const (n₁ + n₂))

theorem ff : Term.Rewrite ((Term.const 5).plus (Term.const 7)) (Term.const 12) := by
    have := @Term.Rewrite.Addition 5 7
    simp only [Nat.reduceAdd] at this
    exact this
#print ff

example : Term.Rewrite ((Term.const 5).plus (Term.const 7)) (Term.const 12) :=
    @Term.Rewrite.Addition 5 7


inductive Term.Reduce : Term → Term → Prop where
|   Add {e₁ e₂ : Term} : e₁.Rewrite e₂ → e₁.Reduce e₂
|   Left {e₁ e₁' e₂ : Term} : e₁.Reduce e₁' → (e₁.plus e₂).Reduce (e₁'.plus e₂)
|   Right {e₁ e₂' e₂ : Term} : e₂.Reduce e₂' → (e₁.plus e₂).Reduce (e₁.plus e₂')

example : Term.Reduce ((Term.const 5).plus (Term.const 7)) (Term.const 12) :=
    Term.Reduce.Add ff

def Term.eval (e : Term) : Nat := match e with
|   .const n => n
|   .plus t₁ t₂ => t₁.eval + t₂.eval

#eval ((Term.const 5).plus (Term.const 7)).eval

theorem RedInv {e₁ e₂ : Term} (he : e₁.Reduce e₂) : e₁.eval = e₂.eval := by
    induction he with
    |   Add h =>
            cases h
            simp [Term.eval]
    |   @Left f₁ f₁' f₂ ah hInd =>
            simp [Term.eval]
            exact hInd
    |   @Right f₁ f₂ f₂' ah hInd =>
            simp [Term.eval]
            exact hInd

theorem Hmml (t₁ t₂ : Term) : (t₁.plus t₂).Reduce (.const (t₁.plus t₂).eval) := by
    induction t₁ generalizing t₂ with
    |   @const n =>
            induction t₂ with
            |   @const m =>
                    simp [Term.eval]
                    apply Term.Reduce.Add
                    apply Term.Rewrite.Addition
            |   @plus x₁ x₂ h₁ h₂ =>

                    sorry
    |   @plus x₁ x₂ h₁ h₂ =>
            sorry

theorem Hmm (t₁ : Term) : Reduce.ReflTransClo Term.Reduce t₁ (.const t₁.eval) := by
    induction t₁ with
    |   @const n =>
            simp [Term.eval]
            apply Reduce.ReflTransClo.refl
    |   @plus e₁ e₂ h₁ h₂ =>
            have := @Term.Reduce

            sorry


theorem normImpNum (he₂ : Reduce.Rel.NormalForm Term.Reduce e₂) : ∃ n, e₂ = .const n := by
    simp [Reduce.Rel.NormalForm, Reduce.Rel.Reducible] at he₂
    induction e₂ with
    |   const m =>
            exact ⟨m, rfl⟩
    |   @plus t₁ t₂ hInd₁ hInd₂ =>
            --simp [Term.Reduce] at he₂
            --have : ∀ (x : Term), ¬(t₁.plus t₂).Reduce x := by sorry
            --have : (t₁.plus t₂).Reduce ()
            simp




theorem Corr {e₁ e₂ : Term} (he : e₁.Reduce e₂)
    (he₂ : Reduce.Rel.Normalizing Term.Reduce e₂) : e₂ = Term.const (e₁.eval) := by

        sorry



#print RedInv
