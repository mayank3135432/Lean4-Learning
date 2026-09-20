// Configure the page size for a standard 16:9 widescreen presentation
#set page(
  paper: "presentation-16-9",
  margin: (x: 2cm, y: 1.5cm),
  fill: rgb("#fafafa") // Off-white background
)

// Set up clean typography
#set text(font: "Liberation Sans", size: 22pt, fill: rgb("#111111"))
#set par(justify: true)

// Automatically create a new slide page for every top-level heading
#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  v(1cm)
  text(fill: rgb("#0066cc"))[#it.body]
  v(0.5cm)
}

// --- PRESENTATION CONTENT ---



= Naive Classical Negation

This presentation shows the side effects of naively introducting Double Negation into Lambda Calculus. 

= The system $S_(→, ¬, ⊥)$

Take a SImply type system with variables and abstractions. 

False is usually constructed as $ ⊥ := lambda x. lambda y. y$ and Negation is usually constructed as $¬A := A → ⊥$.

Let's add false and negation as primitives instead. We get system $S_(→, ¬, ⊥)$ . 

= $S_(→, ¬, ⊥)$ Typing Rules

We have the following rules
- var $ x : A ⊢ x : A $
- arrowintro $ (Gamma, x : A ⊢ y : B) / (Gamma ⊢ lambda x. y : A -> B ) $
= $S_(→, ¬, ⊥)$ Rules
- negIntro // {Γ u A} : Typed (A :: Γ) u .bot → Typed Γ (.lam u) (.neg A) 
    $ (Gamma, x : A ⊢ u : bot) / (Gamma ⊢ lambda x . u : not A ) $

- arrowElim
  // arrowElim {Γ t u A B} : Typed Γ t (.arrow A B) → Typed Γ u A → Typed Γ (.app t u) B
  $ (Gamma ⊢ t : A -> B  #h(50pt)  Gamma ⊢ u : A) / (Gamma ⊢ (t) u : B) $
= $S_(→, ¬, ⊥)$ Rules
- negElim $ (Gamma ⊢ t : not A  #h(50pt)  Gamma ⊢ u : A) / (Gamma ⊢ (t) u : bot) $

= The system $S_(→, ¬, ⊥)^*$
Now let's add Double Negation.
// dneg {Γ u A} : Typed Γ u (.neg (.neg A)) → Typed Γ u A
- dneg $ (Γ ⊢ u : not not A) / (Gamma ⊢ u : A) $

= Example Deduction $lambda k. k x : A$
#image("deductionsample.png")


/* 
= A Concrete Counterexample

// `f : A → B, x : A` (index 0 is `x`, index 1 is `f`)
- ctx23 $:= [A, A -> B]$
// `(λk.(k)f)x`, i.e. `app (lam (app (var 0) (var 2))) (var 0)`
- term23 $:= (lambda k. (k) f) x$
// `(x)f`, the one-step reduct of `term23`
- reduct23 $:= (x) f$

#v(1cm)
Evaluating `term23.toString` gives `((λ. (#0) #2)) #0` — de Bruijn under the hood, $A, B$ symbolically above. */

= Typing $(lambda k.(k)f)x$

We can still derive it, using dneg:
- negElim
  $ (k : not(A -> B) ⊢ k : not(A -> B) #h(30pt) f : A -> B ⊢ f : A -> B) / (k : not(A->B), f : A -> B ⊢ (k) f : bot) $

- negIntro, then dneg
  $ (f : A -> B ⊢ lambda k.(k) f : not not (A -> B)) / (f : A -> B ⊢ lambda k.(k) f : A -> B) $

- arrowElim, combined with $x : A ⊢ x : A$:
  $ f:A->B, x:A ⊢ (lambda k.(k)f)x : B $
/* 
== One β-step Later…

// theorem term23_step : Step term23 reduct23
$ "term23" ▷ "reduct23" $

- term23 was well-typed: $f:A->B, x:A ⊢ (lambda k.(k)f)x : B$
- but $x$'s *only* type is the atom $A$ — never an arrow, never a negation
- so reduct23 $= (x) f$ is typable at *no type at all* in that same context */

Recall that $(lambda k.(k)f)x$ $beta$-reduces to $(x)f$ . 

The Issue
- $x$ is of type $A$
- $f$ is of type $A -> B$
- $(x)f$ CANNOT have type $B$
It shows that Typing is not preserved under Reduction.


= The Problem
// /-- `f : A → B, x : A` (index 0 is `x`, index 1 is `f`). -/
#image("symm_appli.png")

= Next

- $lambda mu$ calculus (Introduces continuation $mu$ variables)
- Symmetric $lambda mu$ calculus (Introduced in Parigot 2000)
- Felleisen's Control Operator
- Interpretations using letcc