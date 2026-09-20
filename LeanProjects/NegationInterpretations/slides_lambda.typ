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



= Lambda Calculus

This presentation introduces Lambda Calculus

= The Calculus

Calculus means "to Calculate". 

Introduced by Alanzo Church to define a notion of computability.

Everything is a higher order function.

Terms are either variables, abstractions or applications
$ e ::= x | lambda x . e | e e $
= Rules

We have the following rules

#rules(
  rule(name: nm($alpha$), $lambda x. M  -> lambda y . M [y/x]$, $y ∉ "FV"(M)$),
  rule(name: nm($eta$), $lambda x. M x -> M$, $x ∉ "FV"(M)$),
  rule(name: nm($beta$), $(lambda x. M) N -> M [N/x]$, ),
)

= Only Functions ? What about booleans ?
We can define booleans using abstractions.
- True $ top := lambda x . lambda y . x $
- False $ bot := lambda x . lambda y . y $
Seems random ?

Remember the ternary operator.

= What about boolean operators ?
Here is how we can define logical operartions.
$ "and" := lambda a . lambda b . a b bot $
$ "or" := lambda a . lambda b . a top b $
$ "not" := lambda a . a bot top $
$ "implies" := lambda a . lambda b . a b top $

= What about numbers ? Church Numerals !

$ 0 := lambda s . lambda z . z $
$ 1 := lambda s . lambda z . s z $
$ 2 := lambda s . lambda z . s (s z) $
$ 3 := lambda s . lambda z . s (s (s z)) $
$ "succ" n := lambda s . lambda z . s (n s z) $
$ "add" := lambda m. lambda n. lambda s . lambda z . m s (n s z) $
= Non Terminating Programs
The Term $(lambda x . x x)(lambda x . x x)$ $beta$-reduces into itself. It will never reduce to a normal form.

You cannot write a program to know whether a term normalizes or not. (Halting Problem).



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

= How to ensure Termination ?

Prevent Self Application. Restrict what inputs a function can take in.

Type Systems !

= Next

- Simple Type System on Lambda Calculus
- Curry Howard Isomorphism


= Simply Typed Lambda Calculus $lambda ->$
Let's say we want a language that can compute boolean and numeric expressions. 
Let's extend $lambda$ calculus with $top$, $bot$, $0$ and $"succ"$ as primitives instead of derived objects.
$ e ::= x | lambda x . e | e e | top | bot | 0 | "succ" e | "if" e "then" e "else" e $
And the types are
$ tau ::= "bool" | "nat" | tau -> tau $

Note : You cannot build polymorphic or dependant types in STLC. That will come later.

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
  rule(name: $"arrowElim"$, $Gamma ⊢ t u : tau_2 $, $Gamma ⊢ t : tau_1 -> tau_2 #h(50pt) Gamma ⊢ u : tau_1$)
)