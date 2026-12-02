// Configure the page size for a standard 16:9 widescreen presentation

#import "@preview/curryst:0.5.1": rule, prooftree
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
#let nm(s) = text(font: "DejaVu Sans Mono", size: 7.5pt, fill: rgb("#555"), s)
#let rules(..rs) = align(center, block(above: 0.9em, below: 0.9em, grid(
  columns: rs.pos().len(), column-gutter: 2.0em, align: bottom,
  ..rs.pos().map(prooftree))))
#let figcap(body) = align(center, text(size: 9pt, style: "italic", body))

// --- PRESENTATION CONTENT ---



= ISWIM

I See What I Mean

A Call by Value Language Bases on Lambda Calculus

= Syntax

Terms are either variables, abstractions or applications
$ e ::= x | lambda x . e | e e $

Values are defined as terms that are either variables or functions.

= Code
```lean
inductive Term
  | var (x : Var)
  | app (M N : Term)
  | lam (M : Term)

def isVal : Term → Prop
  | .var _ => True
  | .lam _ => True
  | .app _ _ => False

def Val := {v : Term // isVal v}
```
= Values

*Insert examples of terms that are values and not values*

= Big Step Semantics

The Partial Function $"EvalR"$ evaluates given Term in Call-by-Value style.
$ "Eval"_v V := V $
$ "Eval"_v (M N) := Q[V\/x] "if" "Eval"_v M = lambda x. Q "and" "Eval"_v N = V $

= Code
#[
  #show raw.where(block: true): set text(size: 17pt)
```lean
inductive EvalR : Term → Val → Prop where
  | value (h : isVal t) : EvalR t ⟨t, h⟩
  | application (hM : EvalR M ⟨.lam Q, by simp only [isVal]⟩)
    (hN :EvalR N v) (hQ : EvalR [Λ| Q⟦v.val⟧] w) : EvalR [Λ| {M}{N}] w

inductive BetaV : Term → Term → Prop where
  | beta {Q : Term} (V : Val) : 
    BetaV [Λ| (λ. Q) {V.val}] [Λ| Q⟦{V.val}⟧]
```
]
= Small Step Semantics : Beta Redex

#rules(
  rule(name: nm($beta$), $(lambda x. M) N -> M [N/x]$, ),
)
Standard Lambda Calculus allows you to do Beta reductions at any possible Beta Redex.

*Call-By-Value* is when you do reductions only at the leftmost outermost $beta$-redex that is not inside a function abstraction.

= Beta Redex Examples
*put free form and call by value examples*



= Small Step Semantics : Evaluation Contexts
Felleisen introduced the concept of Evaluation Contexts in order to specify order of evaluation. 

Every Evaluation Context has a single hole.

$ E := [] | E N | V E $

$E[M]$ is the term obtained by plugging in term M into the hole in $E$.

The point is that the term within the hole will be reduced first.
$ M ->_beta N => E[M] -> E[N] $

= Code
#[
  #show raw.where(block: true): set text(size: 17pt)
```lean
inductive ECtx where
  | hole
  | leftapp (E : ECtx) (N : Term)
  | rightapp (V : Val) (E : ECtx)

def ECtx.plugin : ECtx → Term → Term -- E[M]
  | .hole, M => M
  | .rightapp V E, M => [Λ| {V.val}{E.plugin M}]
  | .leftapp E N, M => [Λ| {E.plugin M}{N}]

inductive EStep : Term → Term → Prop where
  | make (E : ECtx) (h : BetaV M N) : EStep (E.plugin M) (E.plugin N)

```
]

= Decomposing

Any closed term that is not a value can be written as $E[R]$ for some Evaluation Context $E$ and term $R$.

*insert examples*

= Code
```lean
def myterm : Term := [Λ| ((λ. 0) (λ. 0)) ((λ. 0) (λ. λ. 1))]
#eval decompose myterm
/-
E = []((λ. 0) (λ. (λ. 1)))⦄
M = ((λ. 0) (λ. 0)))
E[M] = ((λ. 0) (λ. 0)) ((λ. 0) (λ. λ. 1))
 -/
```

= Proof of Correctness

*Theorem :* For every term $M$ and Value $V$, $ M ->^* V <==> "Eval"_v M = V  $

= Code
#[
  #show raw.where(block: true): set text(size: 17pt)
```lean
-- Lemmas Ommited. Check out the attached lean file.
theorem eval_big_iff_small : EvalR M V ↔ ReflTransClo EStep M V.val := by
  constructor
  · exact eval_big_small
  · intro hMV
    -- EvalR V.val V
    have := @EvalR.value V.val (Val_isVal V)
    exact (@eval_small_big M V.val V) hMV this

```
]

= Evaluation Contexts
In a term $E[M]$, $E$ represents the "rest of the computation".

In other words, $E$ denotes "continuation" / "control contexts".

So now we can encode Scheme Style control operators into the Calculus.



= Idealized Scheme

$ N ::= x | lambda x. N | N N | 𝒞(N) | 𝒜(N) $
We define an operator $𝒜$ that aborts the current Control Context.

$ E[𝒜(N)] ->_C N $

And an operator $𝒞$ that captures the Current Continuation.

$ E[𝒞(N)]->_C N lambda z. 𝒜(E[z]) $


= Idealized Scheme

*insert examples*

=  Typing Rules

/* - arrowElim
  // arrowElim {Γ t u A B} : Typed Γ t (.arrow A B) → Typed Γ u A → Typed Γ (.app t u) B
  $ (Gamma ⊢ t : A -> B  #h(50pt)  Gamma ⊢ u : A) / (Gamma ⊢ (t) u : B) $ */
#rules(
  rule(name: $"var"$, $x : tau ⊢ x : tau$ ),
  rule(name: $"arrowIntro"$, $Gamma ⊢ lambda x. y : tau_1 -> tau_2 $, $ Gamma, x : tau_2 ⊢ y : tau_2 $ )
)

/* - arrowintro $ (Gamma, x : A ⊢ y : B) / (Gamma ⊢ lambda x. y : A -> B ) $ */
#rules(
  rule(name: $"arrowElim"$, $Gamma ⊢ M N : tau_2 $, $Gamma ⊢ M : tau_1 -> tau_2 #h(50pt) Gamma ⊢ N : tau_1$)
)

#rules(
  rule(name: $"dne"$, $Gamma ⊢ 𝒞(M) : alpha $, $Gamma ⊢ M : alpha -> bot -> bot$)
)