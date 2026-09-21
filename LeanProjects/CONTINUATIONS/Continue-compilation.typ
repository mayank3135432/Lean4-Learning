// Continue-compilation.typ
// Compile with:  typst compile Continue-compilation.typ

#set document(
  title: "From Continue.lean to Continue.c",
  author: "Notes on the Lean 4 C backend",
)

#set page(
  paper: "a4",
  margin: (x: 2.2cm, y: 2.4cm),
  numbering: "1 / 1",
  number-align: center,
)

#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)

#show heading: set block(above: 1.4em, below: 0.8em)
#show heading.where(level: 1): set text(size: 16pt)
#show heading.where(level: 2): set text(size: 12.5pt)
#show heading.where(level: 3): set text(size: 11pt, style: "italic")

#set heading(numbering: "1.1")

// ---- code styling -----------------------------------------------------------

#let codebg = rgb("#f4f4f2")
#let rulec = rgb("#d8d8d4")

#show raw: set text(font: "DejaVu Sans Mono", size: 8.6pt)

#show raw.where(block: true): it => block(
  fill: codebg,
  stroke: (left: 2pt + rgb("#9a9a94")),
  inset: (x: 9pt, y: 8pt),
  radius: 2pt,
  width: 100%,
  breakable: true,
  it,
)

#show raw.where(block: false): it => box(
  fill: codebg,
  inset: (x: 2.5pt),
  outset: (y: 2.5pt),
  radius: 2pt,
  it,
)

// Long unbreakable inline-code boxes fight with justification, so turn it off
// wherever lines are short: term lists and table cells.
#set terms(separator: [: ], hanging-indent: 1.1em)
#show terms: it => { set par(justify: false); it }
#show table: it => { set par(justify: false); it }

// ---- small helpers ----------------------------------------------------------

#let note(title, body) = block(
  fill: rgb("#eef2f7"),
  stroke: (left: 2pt + rgb("#5b7fa6")),
  inset: (x: 10pt, y: 9pt),
  radius: 2pt,
  width: 100%,
  breakable: true,
  [*#title.* #body],
)

#let tbl(..args) = table(
  stroke: (x, y) => (
    top: if y == 1 { 0.6pt + rulec } else { 0pt },
    bottom: 0pt, left: 0pt, right: 0pt,
  ),
  inset: (x: 6pt, y: 5pt),
  align: left + top,
  ..args,
)

// =============================================================================

#align(center)[
  #text(size: 20pt, weight: "bold")[From `Continue.lean` to `Continue.c`]

  #v(0.3em)
  #text(size: 11pt)[What the Lean 4 C backend keeps, renames, invents and throws away]

  #v(0.6em)
  #text(size: 9.5pt, fill: luma(90))[
    Lean 4.33.1 · `x86_64-unknown-linux-gnu` · 47 source lines → 474 generated lines
  ]
]

#v(1.2em)
#line(length: 100%, stroke: 0.6pt + rulec)
#v(0.6em)

#outline(depth: 2, indent: 1.2em)

#v(0.6em)
#line(length: 100%, stroke: 0.6pt + rulec)

= The command

```
lean --c=Continue.c Continue.lean
```

`lean` here is the bare compiler binary — no Lake, no package configuration, no
`lakefile.toml` consulted. The flag `-c` / `--c=fname` says: after elaborating the
file, *also* run the code generator and write the C backend's output to `fname`.

The full set of output flags on this toolchain:

#tbl(
  columns: (auto, 1fr),
  table.header([*Flag*], [*Output*]),
  [`-o, --o=`],  [`.olean` — the compiled environment: core terms, proofs, attributes, metadata],
  [`-i, --i=`],  [`.ilean` — a position index consumed by the LSP server],
  [`-c, --c=`],  [`.c` — C source, the default backend],
  [`-b, --bc=`], [LLVM bitcode, the alternative backend],
)

Because only `--c=` was passed, *no `.olean` was produced*. The elaborated
environment was built in memory, used to drive code generation, and discarded.

The `.c` is not compiled here either. Turning it into an object file means
running `leanc -c Continue.c` — a `clang` wrapper that supplies
`-I$(lean --print-prefix)/include` and links against `libleanrt`. Since the source
has no `def main`, the result could only ever be a library object; there is no
entry point.

== The pipeline behind the flag

```
Continue.lean
   │   parsing, macro expansion
   ▼
Syntax
   │   elaboration: type checking, unification, instance resolution
   ▼
Expr                 ← dependently-typed core terms.
   │                   Theorems live here and stop here.
   │   code generator entry: erasure of Prop, of types, of instances
   ▼
LCNF                 ← Lean Compiler Normal Form: A-normal form, simp passes,
   │                   specialisation, lambda lifting, eta expansion, inlining,
   │                   creation of the `_redArg` variants
   ▼
IR (λ_pure)
   │   borrow inference
   ▼
IR (λ_rc)            ← explicit lean_inc / lean_dec inserted
   │
   ▼
C emitter  ──────►  Continue.c
```

#note[Seeing the intermediate form][
  Adding `set_option trace.compiler.ir.result true` at the top of the `.lean` file
  prints the `λ_rc` IR. It is a far more readable rendering of exactly the program
  that ends up in the `.c`, with the same names, the same loops and the same
  reference-counting operations, minus the C boilerplate.
]

= The header

```c
// Lean compiler output
// Module: Continue
// Imports: public import Init public meta import Init
#include <lean/lean.h>
```

`Module: Continue` is derived from the filename relative to `--root` (default: the
current working directory). That module name is what mangles into every emitted
symbol and into the initialiser `initialize_Continue`.

The source file contains no `import` line, but Lean auto-prepends `import Init`.
Under the 4.33 module system this surfaces as both a `public import` and a
`public meta import` — the second supplies syntax and elaborators. This is why
`initialize_Init` is declared twice and called twice at the bottom of the file.

The `#pragma ... ignored` block that follows is boilerplate. Generated code
routinely contains unused parameters — erased type arguments, most of all — and
unused labels, and the warnings would be pure noise.

= Name mangling

Every Lean name becomes a C identifier through a fixed escaping scheme.
Decoding the ones that appear in this file:

#tbl(
  columns: (auto, auto, 1fr),
  table.header([*C symbol*], [*Lean name*], [*Rule*]),
  [`l_fact`],          [`fact`],         [`l_` prefix marks a Lean constant],
  [`l_fact__k`],       [`fact_k`],       [`_` becomes `__`],
  [`l_top__k`],        [`top_k`],        [same],
  [`l_better__fact`],  [`better_fact`],  [same],
  [`l_apply__k`],      [`apply_k`],      [same],
  [`l_Cont_ctorIdx`],  [`Cont.ctorIdx`], [`.` becomes `_`],
  [`v_00_u03b1_38_`],  [the `α` binder], [non-ASCII becomes `_00_uXXXX_`],
  [
    `l___private_`\
    `Continue_0__fact_`\
    `match__1_splitter`
  ],
  [
    a private\
    declaration of\
    module `Continue`
  ],
  [`_private` mangling, with the module name and a hash bucket index],
)

Three suffixes carry real semantic weight, and recognising them makes the file
roughly three times shorter to read:

/ `___lam__0`: A lambda that was *lambda-lifted* to top level. The trailing number
  is its index within the enclosing definition. Its captured variables become
  leading parameters.

/ `___boxed`: A wrapper using the *uniform* calling convention — every argument
  and the result are `lean_object*`, and every argument is *owned*. This variant
  is what gets stored in closures and reached through `lean_apply_n`.

/ `___redArg`: "Reduced arguments": the same function with erased arguments —
  type parameters, instances, proofs — *deleted from the signature*. The
  full-arity symbol survives only as a thin forwarder for callers stuck with the
  uniform convention.

= The runtime object model

Everything is `lean_object*`, a tagged pointer. Four cases matter for this file.

/ Scalars: low bit set, so the pointer *is* the value. A `Nat` below $2^63$ is a
  tagged immediate; `lean_unsigned_to_nat(0u)` produces one with no allocation at
  all. Larger values fall back to a heap-allocated GMP `mpz`. This is why `Nat` is
  never a unary Peano chain at runtime.

/ Constructors: a heap cell with a tag, $m$ pointer fields and $n$ scalar bytes.
  Built with `lean_alloc_ctor(tag, m, n)`, read with `lean_ctor_get(o, i)`,
  discriminated with `lean_obj_tag(o)`. A *nullary* constructor is never
  allocated — it is simply the boxed scalar `lean_box(tag)`.

/ Closures: `lean_alloc_closure(fnptr, arity, fixed)` followed by
  `lean_closure_set(c, i, v)`, applied through `lean_apply_1`, `lean_apply_2`, …

/ Reference counting: non-atomic, inserted by the borrow-inference pass.
  `lean_inc` and `lean_dec` bump and drop. `lean_dec_ref_known(x, 2)` drops a
  constructor cell whose field count is *statically* known, letting the runtime
  skip reading the header to discover the object's size.

#note[Reading the ownership convention off the page][
  A parameter that is never `lean_dec`'d in a function body is *borrowed* — the
  caller retains the reference. A parameter that is `lean_dec`'d is *owned*.
  Results are always owned. This is decided per function, and this file contains
  a clean example of each; see `l_fact` versus `l_fact__k` in the next section.
]

= Definition by definition

== `fact` → `l_fact` plus `l_fact___boxed`

```
def fact : Nat → Nat :=
    fun n => match n with
    |   0 => 1
    |   m + 1 => n * fact m
```

```c
LEAN_EXPORT lean_object* l_fact(lean_object* v_n_1_){
_start:
  v_zero_2_   = lean_unsigned_to_nat(0u);
  v_isZero_3_ = lean_nat_dec_eq(v_n_1_, v_zero_2_);    // <- the `| 0` pattern
  if (v_isZero_3_ == 1) { return lean_unsigned_to_nat(1u); }
  else {
    v_n_6_   = lean_nat_sub(v_n_1_, lean_unsigned_to_nat(1u));  // <- `m` of `m+1`
    v___x_7_ = l_fact(v_n_6_);                         // <- a real C call
    lean_dec(v_n_6_);
    v___x_8_ = lean_nat_mul(v_n_1_, v___x_7_);         // <- `n * _`, the outer n
    lean_dec(v___x_7_);
    return v___x_8_;
  }
}
```

Four observations.

+ *The pattern match became arithmetic.* `| 0` is a `lean_nat_dec_eq` against
  zero, and destructuring `m + 1` is a `lean_nat_sub`. Structural recursion on
  `Nat` in the source is not structural at runtime: the compiler special-cases
  `Nat` to a machine integer or GMP value, so matching is a comparison.

+ *The recursion is a genuine C recursive call.* Because `n * fact m` must
  evaluate `fact m` before multiplying, this is not a tail call, and the `else`
  branch contains no `goto _start` even though the label exists. `fact 100000`
  will exhaust the C stack.

+ *`n` is borrowed.* `v_n_1_` is read three times and never released. The
  `___boxed` wrapper is the owned variant: it calls `l_fact`, then
  `lean_dec`s the argument. That wrapper exists so `fact` can be stored in a
  closure or partially applied, where the uniform convention demands ownership.

+ *Point-free style vanishes.* `fact` is written as `fun n => …` against a
  declared arrow type, but compiles to a genuinely 1-ary C function rather than a
  nullary thunk returning a closure. LCNF eta-expands to the definition's real
  arity.

== `fact_k` → `l_fact__k`, `l_fact__k___lam__0` and its boxed form

```
def fact_k (n : Nat) (k : Nat → Nat) : Nat :=
    match n with
    |   0 => k 1
    |   m + 1 => fact_k m (fun v => k (n * v))
```

The inner `fun v => k (n * v)` captures both `n` and `k`, so it is lifted out:

```c
// captured environment first, then the genuine parameter
LEAN_EXPORT lean_object* l_fact__k___lam__0(lean_object* n,
                                            lean_object* k,
                                            lean_object* v){
  return lean_apply_1(k, lean_nat_mul(n, v));
}
```

and at the allocation site inside `l_fact__k`:

```c
lean_inc(v_n_20_);
v___f_26_ = lean_alloc_closure((void*)(l_fact__k___lam__0___boxed), 3, 2);
lean_closure_set(v___f_26_, 0, v_n_20_);   // n
lean_closure_set(v___f_26_, 1, v_k_21_);   // k
```

Arity 3 with 2 slots pre-filled, so the value behaves as a 1-ary function awaiting
`v`. Note that the *boxed* function pointer is stored: closures always use the
uniform convention.

The recursive call, by contrast with `fact`, becomes a loop:

```c
v_n_20_ = v_n_28_;
v_k_21_ = v___f_26_;
goto _start;
```

This is the entire point of the CPS transform, made visible at the machine level.
`fact` recurses on the C stack; `fact_k` runs in constant stack and instead builds
an $n$-deep chain of heap closures. The base case `k 1` is `lean_apply_1` — a
generic call through a function value the compiler knows nothing about.

Note also the `lean_dec(v_n_20_)` in both branches: here `n` is *owned*, unlike in
`fact`. Borrow inference reaches its conclusion per function, not globally.

== `top_k` → `l_top__k`

```
def top_k : Nat → Nat := fun v => v
```

```c
LEAN_EXPORT lean_object* l_top__k(lean_object* v_v_30_){
  lean_inc(v_v_30_);
  return v_v_30_;
}
```

A perfect miniature of the calling convention. The argument is borrowed, the
result must be owned, and so *the identity function has to increment a reference
count*. The `___boxed` variant takes the argument as owned and `lean_dec`s it
instead.

== `inductive Cont` → no type definition whatsoever

```
inductive Cont (α : Type) : Type where
|   TopK : Cont α
|   CloK : (α → α) → Cont α → Cont α
```

There is no `struct Cont`, no `typedef`, no `enum` anywhere in the generated file.
The representation exists only as a convention baked into every use site:

#tbl(
  columns: (auto, 1fr),
  table.header([*Source*], [*Generated code*]),
  [`Cont.TopK`],
  [`lean_box(0)` — a tagged scalar, never allocated],

  [`Cont.CloK clo k`],
  [`lean_alloc_ctor(1, 2, 0)` plus two `lean_ctor_set` calls],

  [matching on `k`],
  [`lean_obj_tag(k) == 0`],

  [the field `clo`],
  [`lean_ctor_get(k, 0)`],

  [the field `saved_k`],
  [`lean_ctor_get(k, 1)`],
)

The type parameter `α` is erased completely: `Cont Nat` and `Cont String` have
identical runtime representations.

What the inductive *does* emit are four logical helpers — spread across eleven C
symbols once the `___redArg` and `___boxed` variants are counted. Lean 4.33
generates these for every inductive; they back `cases` and `match` compilation.

#tbl(
  columns: (auto, 1fr),
  table.header([*Helper*], [*What it does*]),
  [`Cont.ctorIdx`],
  [returns `0` for `TopK`, `1` for `CloK` — the constructor index as a `Nat`],

  [`Cont.ctorElim`],
  [the generic two-branch eliminator: `TopK` returns `k`, `CloK` performs
   `lean_apply_2(k, clo, saved_k)`],

  [`Cont.TopK_elim`],
  [per-constructor projection; forwards to `Cont.ctorElim___redArg`],

  [`Cont.CloK_elim`],
  [likewise],
)

These are the clearest demonstration of `___redArg` in the file:

```c
LEAN_EXPORT lean_object* l_Cont_ctorIdx(lean_object* v_00_u03b1_38_,
                                        lean_object* v_x_39_){
  return l_Cont_ctorIdx___redArg(v_x_39_);   // alpha dropped, never read
}
```

The `α` parameter is still *present* in the full-arity symbol — callers using the
uniform convention pass `lean_box(0)` for it — but it is dead, and generated code
calls `___redArg` instead. `l_Cont_ctorElim` makes the point more sharply still:
it takes six arguments (`α`, `motive`, `ctorIdx`, `t`, `h`, `k`) of which four are
erased junk. `motive` is a type-level function and `h` is a proof. Only `t` and
`k` reach the real body.

== `apply_k` → `l_apply__k___redArg` plus `l_apply__k`

```
def apply_k (k : Cont α) (v : α) : α :=
    match k with
    |   .TopK => v
    |   .CloK clo saved_k => apply_k saved_k (clo v)
```

```c
LEAN_EXPORT lean_object* l_apply__k___redArg(lean_object* v_k_81_,
                                             lean_object* v_v_82_){
_start:
  if (lean_obj_tag(v_k_81_) == 0) { return v_v_82_; }      // .TopK => v
  else {
    v_a_83_ = lean_ctor_get(v_k_81_, 0); lean_inc(v_a_83_);   // clo
    v_a_84_ = lean_ctor_get(v_k_81_, 1); lean_inc(v_a_84_);   // saved_k
    lean_dec_ref_known(v_k_81_, 2);                           // drop the cell
    v___x_85_ = lean_apply_1(v_a_83_, v_v_82_);               // clo v
    v_k_81_ = v_a_84_;
    v_v_82_ = v___x_85_;
    goto _start;                                              // tail call
  }
}
```

The `α` is auto-bound in the source, so `apply_k`'s real signature is
`{α} → Cont α → α → α`. The C reflects that as a 3-ary `l_apply__k` forwarding to
the 2-ary `___redArg`.

The `lean_inc` / `lean_dec_ref_known(k, 2)` pair is the standard idiom for
"extract the fields, then release the parent": two fields retained, one cell
released. When the cell's reference count is one, the runtime can return that
memory directly to the allocator — and in other contexts, reuse it in place.

== `better_fact` → `l_better__fact` plus `l_better__fact___lam__0`

```
def better_fact (n : Nat) (k : Cont Nat) : Nat :=
    match n with
    |   0 => apply_k k 1
    |   m + 1 => better_fact m (Cont.CloK (fun v => n * v) k)
```

This is the payoff of defunctionalisation, and the generated C shows it exactly.
Set the two allocation sites side by side:

```c
/* fact_k: one closure per level, each one nested inside the next */
v___f_26_ = lean_alloc_closure(l_fact__k___lam__0___boxed, 3, 2);
lean_closure_set(v___f_26_, 0, n);
lean_closure_set(v___f_26_, 1, k);          // <- captures k

/* better_fact: a SMALL closure, plus an explicit cons cell */
v___f_103_ = lean_alloc_closure(l_better__fact___lam__0___boxed, 2, 1);
lean_closure_set(v___f_103_, 0, n);         // <- captures n only
v___x_106_ = lean_alloc_ctor(1, 2, 0);      // Cont.CloK
lean_ctor_set(v___x_106_, 0, v___f_103_);   //   field 0 = the closure
lean_ctor_set(v___x_106_, 1, v_k_98_);      //   field 1 = saved_k
```

`fact_k`'s closure captures `k`, which makes the continuation an opaque black box.
`better_fact`'s closure captures *only `n`*, and "the rest of the continuation"
lives in an explicit cons cell that can be pattern-matched. That structural
difference is precisely what makes `helper` and `equfact` provable — and it is
visible one-to-one in the generated code.

Two smaller points: the `| 0` branch calls `l_apply__k___redArg(k, 1)` *directly*,
because the erased `α` was resolved and dropped at the call site rather than
forwarded through `l_apply__k`; and the recursive call is again a `goto _start`
loop.

== The `_splitter` functions <sec-splitter>

```
l___private_Continue_0__fact_match__1_splitter       (+ ___redArg, + 2 boxed forms)
l___private_Continue_0__apply__k_match__1_splitter   (+ ___redArg)
```

Every `match` in a Lean definition generates an auxiliary `match_1` definition and,
alongside it, a *splitter*: a variant whose motive is arranged so that the `split`
and `fun_induction` tactics and `simp` can case-split on the scrutinee inside a
proof. The two matches in this file — one in `fact`, one in `apply_k` — produced
one splitter each.

Their bodies are the match dispatch again, but with the branches arriving as
*function arguments* rather than inlined:

```c
l___private_Continue_0__fact_match__1_splitter___redArg(n, h_1, h_2){
  if (lean_nat_dec_eq(n, 0)) {
    lean_dec(h_2);                             // drop the unused branch
    return lean_apply_1(h_1, lean_box(0));     // h_1 binds nothing
  } else {
    lean_dec(h_1);
    return lean_apply_1(h_2, lean_nat_sub(n, 1));   // h_2 receives m
  }
}
```

The `lean_box(0)` is the erased argument for the zero branch, which binds no
variables; `h_2` genuinely receives `m`. Note that the `___redArg` form and the
full-arity form have *identical bodies* here — the only erased argument was
`motive`, so nothing was saved — and the compiler emits both regardless.

#note[These are dead code at runtime][
  Nothing ever calls the splitters during execution. They appear in the `.c` only
  because they are `def`s in the environment marked compilable, and the code
  generator performs no whole-program dead-code elimination at this stage. That is
  left to the linker, via `--gc-sections`.
]

== `initialize_Continue`

```c
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Continue(uint8_t builtin) {
  lean_object * res;
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
  _G_initialized = true;
  res = initialize_Init(builtin);  /* error-checked */  lean_dec_ref(res);
  res = initialize_Init(builtin);  /* error-checked */  lean_dec_ref(res);
  return lean_io_result_mk_ok(lean_box(0));
}
```

Every Lean module gets exactly one of these. It is idempotent, it initialises its
imports first — hence `Init` twice, once for the public import and once for the
meta import — and it would then allocate any *closed-term constants* the module
needs: string literals, top-level `initialize` blocks, cached structures. This
module has none, so the body is nothing but the import chain. The return type is
`IO Unit` in the runtime's exception-carrying encoding.

= What is omitted, and why

Everything below is present in `Continue.lean` and contributes *nothing at all* to
`Continue.c` — with the single, partial exception of the type parameter `α`.

== Erased because it runs at elaboration time

/ `#eval fact 7`, `#eval fact_k 7 top_k`, `#eval better_fact 7 .TopK`: `#eval` runs
  in the interpreter while the file is being elaborated. It is a *command*, not a
  declaration, so it leaves no constant in the environment and code generation
  never sees it. Its output went to stdout when `lean` ran, and that was the whole
  of its effect.

/ `#check Nat.strongRecOn`: Likewise a query command, with output but no residue.

== Erased because it is a proof

/ `theorem helper` and `theorem equfact`: Both have `Prop`-valued types. Proofs are
  erased at the very first step of code generation, because proof irrelevance
  means the term carries no information that could influence a result. Note that
  it is the `Prop` *universe* that triggers erasure, not the `theorem` keyword — a
  `def` landing in `Prop` would vanish just as completely.

/ The tactic scripts — `induction`, `simp`, `rw`, `fun_induction`: A tactic block
  is a metaprogram that constructs an `Expr` at elaboration time. That `Expr` is a
  proof, and the proof is erased. Only an indirect residue survives: the
  `_splitter` functions of @sec-splitter, which exist partly because
  `fun_induction` needs them.

/ Equation lemmas — `fact.eq_1`, `fact.eq_def`, and friends: Auto-generated, and
  `Prop`-valued, so erased on the same grounds.

== Erased because it is type-level

/ `inductive Cont`, as a type: No struct, typedef or enum is emitted. The
  representation is compiled into each use site instead, as tag tests and
  `lean_alloc_ctor` calls.

/ The parameter `α`: Types have no runtime content. This is the one partial
  exception in the list — `α` survives as a *dead* `lean_object*` parameter in the
  non-`___redArg` wrappers, where callers using the uniform convention pass
  `lean_box(0)` for it. It is never read.

/ `Cont.rec`, `Cont.casesOn`, `Cont.noConfusion`: Recursors are non-computable as
  far as the code generator is concerned. Every `match` is compiled directly to
  tag tests rather than routed through a recursor.

/ `Cont.TopK` and `Cont.CloK` as standalone functions: Constructors are inlined at
  each use as `lean_box(0)` or `lean_alloc_ctor`. Only a *partially applied*
  constructor would force a wrapper function to be emitted.

== Absent because it was never requested

/ The elaborated core terms: The `Expr` bodies, universe levels, attributes,
  `Cont`'s type signature and its constructor types all live in the `.olean`,
  which this invocation did not produce. The `.c` carries *only* executable
  content.

/ A `main` function or any entry point: There is no `def main` in the source, so
  the generated file is library-only.

= What is added, with no direct source counterpart

The mirror image of the previous section. Of the 29 symbols declared at the top of
the generated file, most correspond to nothing a reader wrote:

#tbl(
  columns: (auto, 1fr),
  table.header([*Count*], [*Artefact*]),
  [9], [`___boxed` wrappers — calling-convention adapters],
  [7], [`___redArg` variants — erased-argument specialisations],
  [2], [lifted lambdas, `___lam__0`],
  [11], [symbols implementing the four `Cont` eliminator helpers],
  [6], [`_splitter` functions — proof infrastructure, dead at runtime],
  [1], [`initialize_Continue`],
  [—], [every `lean_inc`, `lean_dec` and `lean_dec_ref_known`, inserted by borrow
        inference; the source reads as though garbage-collected],
  [—], [the three `goto _start` loops produced by tail-call elimination],
)

Forty-seven lines of Lean — of which seventeen are proofs, `#eval`s and `#check`s
that vanish without trace — become 474 lines of C, generated from five computable
definitions and one inductive type.

= Summary

`lean --c=` dumps the code generator's C backend output. Everything `Prop`-typed —
both theorems and all the tactic work behind them — disappears without trace, as
do the `#eval` and `#check` commands. Every type and type parameter is erased. The
`Cont` inductive has no C representation at all, only tag tests and
`lean_alloc_ctor` calls at its use sites.

What remains is the five computable definitions, each split into a fast version
plus adapters: `___boxed` for uniform, owned-argument calls and `___redArg` for
erased arguments. Lambdas are lifted to top level, explicit reference counting is
inserted throughout, and self-tail-calls become `goto _start`.

The generated code makes the file's actual thesis legible at the machine level.
`fact` recurses on the C stack. `fact_k` trades that stack growth for an opaque
heap chain of closures. And `better_fact` trades *that* for an explicit `CloK`
cons list whose closures capture only `n` — a data structure that can be
pattern-matched, which is precisely why `helper` and `equfact` go through.
