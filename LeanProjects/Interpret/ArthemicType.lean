@[grind]
inductive Term : Type where
|   true
|   false
|   Zero
|   Succ : Term → Term
|   Pred : Term → Term
|   isZero : Term → Term
|   Cond : Term → Term → Term → Term

inductive type where
|   bool
|   nat

@[grind]
inductive Term.istype : Term → type → Prop where
|   casetrue : Term.istype .true .bool
|   casefalse : Term.istype .false .bool
|   caseCond {t t₁ t₂ : Term} {τ : type} :
        t.istype .bool → t₁.istype τ → t₂.istype τ →
        Term.istype (.Cond t t₁ t₂) τ
|   caseZero : Term.istype .Zero .nat
|   caseSucc {t : Term} : t.istype .nat → Term.istype t.Succ .nat
|   casePred {t : Term} : t.istype .nat → Term.istype t.Pred .nat
|   caseisZero {t : Term} : t.istype .nat → Term.istype t.isZero .bool

example : ¬ Term.istype .true .nat := by
    intro hn
    cases hn
    --grind


/-
1. If true : R, then R = Bool.
 -/
example {R : type} : (Term.true).istype R → R = .bool := by
    intro h
    have := Term.istype.casetrue
    apply Classical.byContradiction
    intro hn
    grind

theorem inverseType₁ {R : type} : (Term.true).istype R → R = .bool := by
  intro h
  cases h
  rfl
/-
2. If false : R, then R = Bool.2
 -/
theorem inverseType₂ {R : type} : (Term.true).istype R → R = .bool := by
    intro h
    cases h
    rfl
/-
3. If `if t1then t2else t3` : R, then `t1` : Bool, `t2` : R, and `t3` : R
 -/
theorem inverseType₃ {R : type} : (Term.Cond t₁ t₂ t₃).istype R → t₁.istype .bool ∧ t₂.istype R ∧ t₃.istype R := by
    intro h
    cases h
    rename_i a₀ a₁ a₂
    exact ⟨a₀, a₁, a₂⟩


/-
4. if 0 : R, then R = Nat
 -/
theorem inverseType₄ {R : type} : (Term.Zero).istype R → R = .nat := by
    intro h
    cases h
    rfl

/-
5. If succ t1: R, then R = Nat and t1: Nat.
 -/
theorem inverseType₅ {R : type} : (Term.Succ t₁).istype R → R = .nat ∧ t₁.istype .nat := by
    intro h
    cases h
    grind

/-
6. If pred t1: R, then R = Nat and t1: Nat.
 -/
theorem inverseType₆ {R : type} : (Term.Pred t₁).istype R → R = .nat ∧ t₁.istype .nat := by
    intro h
    cases h
    grind

/-
7. If iszero t1: R, then R = Bool and t1: Nat.
 -/
theorem inverseType₇ {R : type} : (Term.isZero t₁).istype R → R = .bool ∧ t₁.istype .nat := by
    intro h
    cases h
    grind

theorem types_unique {t : Term} {R₁ R₂ : type} : t.istype R₁ → t.istype R₂ → R₁ = R₂ := by
    induction t <;> grind

/-
every subterm of a well-typed term is well typed
-/
@[grind, simp]
def Term.subterm_Of (r : Term) (s : Term) : Prop := -- r ⊂ s
    match s with
    |   .true => False
    |   .false => False
    |   .Zero => False
    |   .Succ subs => r = subs ∨ r.subterm_Of subs
    |   .Pred subs => r = subs ∨ r.subterm_Of subs
    |   .isZero subs => r = subs ∨ r.subterm_Of subs
    |   .Cond ta tb tc => r = ta ∨ r = tb ∨ r = tc ∨
            r.subterm_Of ta ∨ r.subterm_Of tb ∨ r.subterm_Of tc

def Term.WellTyped (t : Term) : Prop := ∃ τ : type, t.istype τ
theorem subterm_well_typed (t : Term) (ht : t.WellTyped) :
    ∀ s : Term, s.subterm_Of t → s.WellTyped := by
    unfold Term.WellTyped
    unfold Term.WellTyped at ht
    rcases ht with ⟨τ, hτ⟩
    intro s hs
    induction t generalizing τ
    grind
    grind
    grind
    grind
    grind
    grind
    rename_i a a₁ a₂ a_ih₂ a_ih₁ a_ih
    simp at hs
    cases hs
    grind
    rename_i h
    cases h
    grind
    rename_i h
    cases h
    grind
    rename_i h
    cases h
    grind
    rename_i h
    cases h
    grind
    rename_i h
    have : a₂.istype τ := by grind
    exact a_ih τ this h


/-
Term Reduction
 -/

@[grind]
def Term.isNumVal (t : Term) : Prop := match t with
|   .Zero => True
|   .Succ t' => t'.isNumVal
|   _ => False
@[grind]
def Term.isBoolVal (t : Term) : Prop := match t with
|   .true => True
|   .false => True
|   _ => False



@[grind]
inductive Term.Reduce : Term → Term → Prop
|   EifTrue (r₂ r₃ : Term) :
        Reduce (.Cond .true r₂ r₃) r₂
|   EifFalse (r₁ r₃ : Term) :
        Reduce (.Cond .false r₁ r₃) r₃
|   EifStep (t t' r₂ r₃ : Term) :
        Reduce t t' →
        Reduce (.Cond t r₂ r₃) (.Cond t' r₂ r₃)
|   ESucc (t₁ t₂ : Term) : t₁.Reduce t₂ → (t₁.Succ).Reduce (t₂.Succ)
|   EPredZero : (Term.Zero.Pred).Reduce Term.Zero
|   EPredSucc (nv : Term) (hnv : nv.isNumVal) : nv.Succ.Pred.Reduce nv
|   EPred (t₁ t₂ : Term) : t₁.Reduce t₂ → (t₁.Pred).Reduce (t₂.Pred)
|   EisZeroZero : (Term.Zero.isZero).Reduce Term.true
|   EisZeroSucc (nv : Term) (hnv : nv.isNumVal) : (nv.Succ.isZero).Reduce Term.false
|   EisZero (t₁ t₂ : Term) : t₁.Reduce t₂ → (t₁.isZero).Reduce (t₂.isZero)

theorem numVal_no_step {t : Term} (hnv : t.isNumVal) {t' : Term} (hred : t.Reduce t') : False := by
    induction t generalizing t' with
    | Zero =>
        -- Zero has no reduction rules
        cases hred
    | Succ t ih =>
        -- A Succ term only reduces via ESucc if its inner term reduces
        cases hred with
        | ESucc _ _ hstep =>
            exact ih hnv hstep
    | true => cases hnv
    | false => cases hnv
    | Pred _ => cases hnv
    | isZero _ => cases hnv
    | Cond _ _ _ => cases hnv


--def Term.isVal
theorem DetReduce (t : Term) (t' : Term) (t'' : Term) :
    t.Reduce t' → t.Reduce t'' → t' = t'' := by
    intro h1 h2
    induction h1 generalizing t'' with
    | EifTrue r₂ r₃ =>
        cases h2 with
        | EifTrue => rfl
        | EifStep _ _ _ _ h_step => cases h_step

    | EifFalse r₁ r₃ =>
        cases h2 with
        | EifFalse => rfl
        | EifStep _ _ _ _ h_step => cases h_step

    | EifStep c c' r₂ r₃ h_step ih =>
        cases h2 with
        | EifTrue => cases h_step
        | EifFalse => cases h_step
        | EifStep _ c'' _ _ h_step' =>
            rw [ih c'' h_step']

    | ESucc t₁ t₂ h_step ih =>
        cases h2 with
        | ESucc _ t₂' h_step' =>
            rw [ih t₂' h_step']

    | EPredZero =>
        cases h2 with
        | EPredZero => rfl
        | EPred _ _ h_step => cases h_step

    | EPredSucc nv hnv =>
        cases h2 with
        | EPredSucc => rfl
        | EPred _ _ h_step =>
            -- If h2 stepped via EPred, then nv.Succ must have stepped via ESucc
            cases h_step with
            | ESucc _ _ h_inner =>
                -- But nv is a numeric value, so h_inner is impossible!
                exfalso
                exact numVal_no_step hnv h_inner

    | EPred t₁ t₂ h_step ih =>
        cases h2 with
        | EPredZero => cases h_step
        | EPredSucc nv hnv =>
            cases h_step with
            | ESucc _ _ h_inner =>
                exfalso
                exact numVal_no_step hnv h_inner
        | EPred _ t₂' h_step' =>
            rw [ih t₂' h_step']

    | EisZeroZero =>
        cases h2 with
        | EisZeroZero => rfl
        | EisZero _ _ h_step => cases h_step

    | EisZeroSucc nv hnv =>
        cases h2 with
        | EisZeroSucc => rfl
        | EisZero _ _ h_step =>
            cases h_step with
            | ESucc _ _ h_inner =>
                exfalso
                exact numVal_no_step hnv h_inner

    | EisZero t₁ t₂ h_step ih =>
        cases h2 with
        | EisZeroZero => cases h_step
        | EisZeroSucc nv hnv =>
            cases h_step with
            | ESucc _ _ h_inner =>
                exfalso
                exact numVal_no_step hnv h_inner
        | EisZero _ t₂' h_step' =>
            rw [ih t₂' h_step']


theorem nat_canonical {t : Term} (h : t.istype .nat) (hbv : t.isBoolVal) : False := by
  cases h <;> cases hbv

theorem bool_canonical {t : Term} (h : t.istype .bool) (hnv : t.isNumVal) : False := by
  cases h <;> cases hnv

theorem stuff (t : Term) (ht : t.WellTyped) : t.isBoolVal ∨ t.isNumVal ∨ (∃ t', t.Reduce t') := by
    unfold Term.WellTyped at ht
    rcases ht with ⟨τ, hτ⟩
    sorry
