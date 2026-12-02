# TypeGuess PoC: Refinement-Type Guessing Game in Lean 4 — Specification

Nov 18, 2026 · @Muffin Zones

## Overview and goals

The proof of concept is a Lean 4 library in which a player guesses a hidden refinement type over `Int` by typing `#guess` commands in the editor. Each guess gets feedback in the infoview: a relation class, a similarity score from property-based sampling, shrunk counterexamples, and an exact verdict. There is no web UI: the Lean editor is the game interface, and the `.lean` file is the game log.

Goals:

1. **Playable loop**: `#puzzle` starts a puzzle, `#guess` returns feedback within about 1 second, and a correct guess ends the game.
2. **Useful feedback**: a relation class (equal, too strict, too loose, overlap, disjoint), a similarity score, and minimal witnesses.
3. **Sound by construction**: the evaluator is proven equal to the semantics, witnesses are always genuine, and a win is decided exactly, not estimated.
4. **Extensible**: the sampling and scoring pipeline is written against an abstract base type, so lists and trees can be added later without rewriting it.

## Scope

The PoC covers one tier only: one-variable linear integer arithmetic. That keeps every stage exact and testable.

**In scope**

- Base type `Int` only. Nat-style puzzles are written as `x ≥ 0 ∧ …`.
- Predicates built from linear terms, `/` and `%` by positive literals, comparisons, and `∧ ∨ ¬`.
- The `#puzzle`, `#guess`, `#history`, `#hint` and `#giveup` commands, with feedback in the infoview.
- Seeded sampling, scoring, witness shrinking, three difficulty levels.
- An exact equivalence check (a window decision procedure) plus an `omega` proof certificate on a win.
- A bank of 12 puzzles in JSON, and a validation executable.

**Out of scope**

- Lists, trees, graphs, expressions, functions.
- Multiple variables, pairs, dependent refinements.
- Nonlinear arithmetic (`x * x`, `x % y`).
- Web or CLI interfaces, multiplayer, persistence across files.
- Hiding the puzzle from a player who inspects the environment with metaprogramming (honour system for the PoC).

**Stretch, if time allows**

- A machine-checked proof of the periodicity lemma behind the exact check.
- Pairs `{(a, b) : Int × Int | …}`.
- A `BitVec` tier using `bv_decide`.

## Game model and rules

A game is one puzzle and an ordered sequence of guesses in one `.lean` file. It ends when a guess is exactly equivalent to the hidden type, or when the player gives up.

- **Puzzle**: `id`, hidden predicate `T`, difficulty, window radius `R`, seed, optional guess budget.
- **Guess**: a predicate `U` over the same variable `x : Int`.
- **State**: an environment extension holds the active puzzle and the guess history. Lean re-elaborates the file on every edit, so the `#guess` commands in the file *are* the history, and replay is deterministic.
- **Win**: the exact check proves `∀ x, T x ↔ U x`. A sampled score of 100% alone never counts as a win.
- **Budget**: if `maxGuesses` is set, guesses after the budget are rejected with a message. Default: unlimited.

Relation classes, all decided exactly by the window procedure in the Exact check section:

| Class | Meaning | Player reading |
| --- | --- | --- |
| Equal | T ≡ U | Solved |
| Too strict | U ⊊ T | You reject some valid values |
| Too loose | T ⊊ U | You accept some invalid values |
| Overlap | Neither contains the other, T ∩ U non-empty | Partly right |
| Disjoint | T ∩ U empty | Entirely off |

## Predicate language

Guesses and hidden types are written in a small embedded DSL. It is parsed into a `Pred` AST that has two meanings, a `Prop` and a `Bool`, proven to agree.

**Grammar**

```
type ::= "{" "x" ":" "Int" "|" pred "}"
pred ::= term rel term | pred "∧" pred | pred "∨" pred | "¬" pred
       | lit "∣" term | "true" | "false" | "(" pred ")"
term ::= lit | "x" | term "+" term | term "-" term | "-" term
       | lit "*" term | term "/" lit | term "%" lit | "(" term ")"
rel  ::= "<" | "≤" | "=" | "≠" | "≥" | ">"
```

Precedence: `¬` binds tightest, then `∧`, then `∨`. `k ∣ t` is sugar for `t % k = 0`.

**Tier restrictions**, each with its own error message:

- Multiplication only by a literal on the left (`3 * x`, never `x * x`).
- `/` and `%` only by a positive literal.
- At most 64 AST nodes and literals with absolute value at most 10^6.

**Semantics** follow Lean core: `/` is `Int.ediv` and `%` is `Int.emod`, so for a positive `m`, `x % m` lies in `[0, m)`, including for negative `x`. The feedback help text states this, because it differs from C and Python.

**Lean representation**

```lean
inductive Term where
  | lit (n : Int) | var
  | add (a b : Term) | sub (a b : Term) | neg (a : Term)
  | smul (k : Int) (a : Term)
  | div (a : Term) (m : Nat) | mod (a : Term) (m : Nat)   -- m > 0 checked at parse

inductive Rel where | lt | le | eq | ne | ge | gt

inductive Pred where
  | tt | ff | rel (r : Rel) (a b : Term)
  | and (p q : Pred) | or (p q : Pred) | not (p : Pred)

def Pred.denote : Pred → Int → Prop
def Pred.eval   : Pred → Int → Bool
theorem Pred.eval_iff (p : Pred) (x : Int) : p.eval x = true ↔ p.denote x
instance : DecidablePred p.denote  -- via eval_iff
```

The pretty-printer must round-trip: `parse (pretty p) = p` for every `p`.

## Architecture and module layout

The code is one Lake package, `TypeGuess`, with ten modules in three layers: language (pure, proven), engine (pure, tested), and frontend (meta code). Only the frontend touches `CommandElabM`, so the engine can later be reused by a CLI or a server.

| Module | Layer | Responsibility | Key definitions |
| --- | --- | --- | --- |
| `Lang/Pred.lean` | Language | AST, semantics, evaluator | `Term`, `Pred`, `denote`, `eval`, `eval_iff` |
| `Lang/Pretty.lean` | Language | Printing in DSL syntax | `Pred.pretty` |
| `Lang/Analysis.lean` | Language | Static facts about a predicate | `constants`, `period`, `bound`, `size` |
| `Engine/Sample.lean` | Engine | Seeded sampler and strata | `SampleSpec`, `drawBase`, `drawStrata` |
| `Engine/Score.lean` | Engine | Agreement table, score, precision, recall | `Table`, `score` |
| `Engine/Shrink.lean` | Engine | Witness search and greedy shrinking | `findWitness`, `shrinkWhile` |
| `Engine/Exact.lean` | Engine | Window decision procedure, relation class | `window`, `relation` |
| `Front/Syntax.lean` | Frontend | Syntax categories, elaboration to `Pred` | `tg_pred`, `tg_term`, `elabPred` |
| `Front/Puzzle.lean` | Frontend | JSON loading, game state | `Puzzle`, `gameExt` |
| `Front/Commands.lean` | Frontend | Commands, feedback rendering, `omega` certificate | `#puzzle`, `#guess`, `render` |

One extra executable, `lake exe validate`, checks the puzzle bank. Tests live in `TypeGuessTest/`.

**Data flow for one `#guess`**

1. Parse the syntax into a `Pred` and check the tier restrictions.
2. Load `T` and the `SampleSpec` from the active puzzle.
3. Exact: compute the window from `Analysis` for both predicates and classify the relation.
4. Sample: draw the base sample and the strata, fill the table, compute the score.
5. Witnesses: pick disagreements from the strata and shrink them; fall back to a window scan if none were sampled.
6. On Equal, try the `omega` certificate.
7. Render the feedback for the difficulty level with `logInfo`, and append to the history.

**Dependencies**: a pinned Lean 4 toolchain, Plausible (generators and `Shrinkable`), and `Lean.Data.Json` from core. Pin every version in `lakefile.lean` and `lean-toolchain`.

## Sampling and scoring

The score is the Jaccard similarity of T and U under a fixed, declared measure: uniform over the window `[-R, R]` (default R = 1000). The engine estimates it from N = 2000 seeded samples. Because the Int tier can be enumerated, the exact value is also computable, and tests use it as the oracle.

**Measure and determinism**

- `SampleSpec` = `{ R : Nat, N : Nat, seed : Nat }`, taken from the puzzle.
- The generator is seeded from the puzzle's `seed` only, so the same guess always gets the same score, whatever came before it.
- `scoreMode := .sampled | .exact` is a configuration option. The default `.sampled` exercises the PBT pipeline; `.exact` enumerates the window.

**Strata** (used to find witnesses, never counted in the score)

| Stratum | Contents | Cap |
| --- | --- | --- |
| Boundary | c - 1, c, c + 1 for every constant c in T and U, plus c times each divisor | 300 |
| Residues | 0 to L - 1, shifted near 0, +B and -B (L = period, B = bound) | 300 |
| Inside T | Members of T in the window, cached at puzzle load | 200 |
| Inside U | Members of U in the window, by rejection | 200 |
| Far | Values just beyond the window, to catch differences outside it | 50 |

**Agreement table** over the base sample: a = in both, b = in T only (too strict), c = in U only (too loose), d = in neither.

```latex
\text{score} = \frac{a}{a + b + c}, \qquad \text{precision} = \frac{a}{a + c}, \qquad \text{recall} = \frac{a}{a + b}
```

If a + b + c = 0 (both empty on the sample), the score is 1 and the exact check decides. Scores are shown as whole percentages. With N = 2000, the sampling error should stay within about ±3 points; the test suite enforces this against the exact value.

The score is never shown as 100% unless the exact relation is Equal. A non-equal guess that samples perfectly is shown as 99%, which signals that a difference exists outside the sampled points.

## Witness search and shrinking

For each kind of disagreement (too strict: T ∧ ¬U; too loose: U ∧ ¬T), the engine reports at most one witness: the smallest disagreement it can find, ordered by absolute value with positives first on ties.

1. **Collect**: every value from the base sample and the strata where `T.eval x ≠ U.eval x`, split by kind.
2. **Pick**: for each kind, the candidate with the smallest absolute value.
3. **Shrink**: greedily apply shrink steps toward 0 (Plausible's `Shrinkable Int`, plus ±1 and halving), keeping a step only if the value stays in the same kind. Stop at a fixpoint or after 100 steps.
4. **Fall back**: if the exact check reports a difference of a kind but sampling found no witness for it, scan the window outward from 0 and take the first hit. Feedback marks it *found by exhaustive check*.
5. **Confirm**: re-evaluate the witness with `Pred.eval`. By `eval_iff` this is sound; the witness is never wrong.

The tests compare each shrunk witness with the true minimal witness from a window scan. The target is that shrinking matches the true minimum in at least 90% of cases; it must always be a genuine disagreement.

## Exact check

In this tier, equivalence and every relation class can be decided exactly by checking a finite window, because every predicate is periodic outside a computable bound. `omega` then adds a proof certificate on a win, but the decision never depends on it.

**Periodicity lemma (the basis of the window procedure)**

Every term in the grammar is quasi-affine: there is a period L > 0 and a drift k with t(x + L) = t(x) + k for all x. An atom compares the difference of two such terms with 0. With non-zero drift, the atom is eventually constant on each side; with zero drift, it is periodic. So for every predicate P there are L > 0 and B ≥ 0 such that:

- for all x > B, P(x) ↔ P(x + L)
- for all x < -B, P(x) ↔ P(x - L)

`Analysis.period` computes L as the lcm of the divisors, multiplied through nesting (inside `t / m`, the inner period is multiplied by m). `Analysis.bound` computes B from an upper bound on the gap between each term and its linear part. For two predicates, take L = lcm(L\_T, L\_U) and B = max(B\_T, B\_U).

**Window procedure**

1. W = \[-B - L, B + L\].
2. Evaluate T and U on every x in W, counting the agreement table exactly.
3. Classify: Equal if b = c = 0; Too strict if c = 0 and b > 0; Too loose if b = 0 and c > 0; Disjoint if a = 0; otherwise Overlap.
4. Cap: if W has more than 2 × 10^6 points, skip the exact check and say so; no win is possible with that guess. Puzzle validation keeps hidden types well below the cap.

The lemma is assumed in the PoC and enforced by property tests (see Testing). A machine-checked proof is a stretch goal.

**`omega` certificate on a win**

- Build the goal `∀ x : Int, T.denote x ↔ U.denote x`, then run `intro x; simp only [Pred.denote, Term.denote]; omega` with a 200,000-heartbeat cap.
- On success, add the theorem `TypeGuess.solved_<puzzle id>` to the environment and say "certified by omega".
- On failure, the win stands (the window procedure decided it) and the message says "certificate unavailable". Lean's documentation describes its `omega` as incomplete, so a failure is not a refutation.
- The M0 spike checks that `omega` handles goals with `↔`, `∨` and `¬` over `/` and `%` by literals. If not, normalise to two implications before calling it.

## Frontend: commands and feedback

The player works in a `.lean` file that imports `TypeGuess`. Every command reports through `logInfo` or `logError`, so feedback appears in the infoview next to the command.

**Commands**

- `#puzzle "p04"` starts a puzzle and prints its base type, difficulty and guess budget. A second `#puzzle` in the same file starts a new game.
- `#guess {x : Int | <pred>}` evaluates one guess.
- `#history` lists the guesses so far with their relation and score.
- `#hint` reveals one witness, even on hard. It counts as a guess.
- `#giveup` reveals the hidden type and ends the game.
- `set_option typeguess.difficulty "easy"` overrides the puzzle's difficulty.

**What each difficulty shows**

| Difficulty | Relation | Score | Precision and recall | Witnesses |
| --- | --- | --- | --- | --- |
| Easy | Yes | Yes | Yes | Both kinds |
| Medium | Yes | Yes | No | One, of the larger kind |
| Hard | No | Yes | No | None (use `#hint`) |

**Example session (difficulty set to easy, window R = 1000)**

```lean
import TypeGuess

#puzzle "p04"
-- Puzzle p04 · base type Int · medium, played on easy · unlimited guesses

#guess {x : Int | x > 0}
-- Guess 1 · too loose · score 33% (precision 33%, recall 100%)
-- Accepted by you, not by the hidden type: 1

#guess {x : Int | x > 0 ∧ x % 2 = 0}
-- Guess 2 · overlap · score 25% (precision 33%, recall 50%)
-- Rejected by you, in the hidden type: 3
-- Accepted by you, not by the hidden type: 2

#guess {x : Int | 0 < x ∧ 3 ∣ x}
-- Guess 3 · exact match, solved in 3 guesses
-- Certified by omega: TypeGuess.solved_p04
```

**Errors** use `logError` with the source position: parse errors, tier violations ("nonlinear term `x * x` is not supported in this tier"), no active puzzle, budget exhausted, and a guess after a win.

## Puzzle format and starter bank

Puzzles are JSON files in `puzzles/`, one per puzzle. The hidden predicate is a string in the same DSL, parsed at load time with `Lean.Parser.runParserCategory` on the `tg_pred` category, so guesses and puzzles share one parser.

```json
{
  "id": "p04",
  "title": "Thirds",
  "difficulty": "medium",
  "hidden": "x > 0 ∧ x % 3 = 0",
  "window": 1000,
  "samples": 2000,
  "seed": 42,
  "maxGuesses": null
}
```

**Validation** (`lake exe validate`) rejects a puzzle unless:

- the hidden string parses and meets the tier restrictions;
- its exact window has at most 10^5 points;
- T has at least one member in `[-R, R]`, and is equivalent to neither `true` nor `false`;
- it gets flagged (not rejected) if the guess `true` or `false` scores above 90%, so a near-trivial puzzle like p06 is a deliberate choice;
- `omega` certifies T ↔ T after a round trip through the pretty-printer, which checks the certificate path.

**Starter bank (12 puzzles)**

| Id | Hidden predicate | Difficulty | What it exercises |
| --- | --- | --- | --- |
| p01 | x > 5 | Easy | Single threshold |
| p02 | x ≥ -3 ∧ x ≤ 3 | Easy | Finite interval |
| p03 | x % 2 = 0 | Easy | Parity, negatives under `emod` |
| p04 | x > 0 ∧ x % 3 = 0 | Medium | Threshold and residue |
| p05 | x < 0 ∨ x > 100 | Medium | Union of two rays |
| p06 | x ≠ 7 | Medium | Cofinite set, score near 100% |
| p07 | x % 5 = 2 ∨ x % 5 = 3 | Medium | Two residues |
| p08 | (2 \* x + 1) % 7 = 0 | Hard | Linear term under mod (x ≡ 3 mod 7) |
| p09 | x / 4 = 3 | Hard | Division (x from 12 to 15) |
| p10 | x % 6 = 0 ∨ (x > 50 ∧ x < 60) | Hard | Periodic and finite parts mixed |
| p11 | x = 42 | Hard | Singleton, tests the strata |
| p12 | x ≥ 0 ∧ x % 2 = 0 ∧ ¬(x % 3 = 0) | Hard | Negation inside a conjunction |

## Milestones and plan

The plan has six milestones, about 19 working days for one developer. That's a rough estimate, to revisit after M0. Each milestone ends in something runnable.

1. **M0 · Spike (2 days).** Create the Lake project, pin the toolchain, add Plausible. Confirm three assumptions: `omega` closes `↔`/`∨`/`¬` goals with `/` and `%` by literals; `runParserCategory` can parse puzzle strings in a custom category; `Int` `/` and `%` behave as documented.
   - Exit: a scratch file shows all three, or a written workaround for each failure.
2. **M1 · Language core (4 days).** `Term`, `Pred`, `denote`, `eval`, the `eval_iff` proof, `Analysis` (constants, period, bound, size), and the pretty-printer.
   - Exit: `eval_iff` compiles with no `sorry`; property tests for period, bound and round-trip pass.
3. **M2 · Syntax and game state (3 days).** Syntax categories, `elabPred`, tier checks, puzzle JSON loader, environment extension, a `#puzzle` and `#guess` that print the parsed AST.
   - Exit: the example session parses and stores its history.
4. **M3 · Engine (4 days).** Seeded sampler, strata, agreement table, score, witness search and shrinking, rendering for the three difficulties.
   - Exit: sampled scores are within ±3 points of exact on the test corpus; golden feedback tests pass.
5. **M4 · Exact check and win flow (3 days).** Window procedure, relation classes, cap handling, the `omega` certificate and theorem emission, `#hint`, `#giveup`, `#history`.
   - Exit: window results match brute force on 10,000 random pairs; all 12 hidden types certify against themselves.
6. **M5 · Puzzle bank and playtest (3 days).** The 12 puzzles, `lake exe validate`, three playtesters, tuning of the strata and messages.
   - Exit: the acceptance criteria below are met.

Stretch, after M5: prove the periodicity lemma, add pairs, add a `BitVec` tier with `bv_decide`.

## Testing and acceptance criteria

The Int tier has an exact oracle (window enumeration), so every probabilistic part of the engine is tested against ground truth, not just against itself.

| Test | Kind | Property checked | Volume |
| --- | --- | --- | --- |
| Evaluator | Proof | `eval_iff` holds for every predicate | All predicates |
| Round-trip | Plausible | `parse (pretty p) = p` | 10,000 random predicates |
| Periodicity | Plausible | For x beyond B, P(x) = P(x + L) and P(-x) = P(-x - L) | 10,000 predicates, 50 points each |
| Window soundness | Plausible | Window relation equals brute force on \[-20,000, 20,000\] | 10,000 random pairs |
| Score accuracy | Plausible | Sampled score within ±3 points of exact | 95% of 5,000 pairs |
| Witness validity | Plausible | Every reported witness is a real disagreement of the stated kind | 10,000 pairs, zero failures |
| Witness minimality | Plausible | Shrunk witness equals the true minimum | at least 90% of 5,000 pairs |
| Determinism | Unit | The same guess twice gives identical output | every puzzle |
| Feedback text | Golden (`#guard_msgs`) | Exact infoview output for scripted sessions | 2 sessions per puzzle |
| Latency | Benchmark | `#guess` time in the editor | every puzzle |

Random predicates come from a size-bounded `Pred` generator (at most 20 nodes, literals within ±200, divisors from 2 to 12), so windows stay small enough for brute force.

**Acceptance criteria**

- [ ] All 12 puzzles pass `lake exe validate`.
- [ ] Each puzzle can be won, and at least 10 of the 12 wins come with an `omega` certificate.
- [ ] Zero invalid witnesses and zero wrong relation classes across the property tests.
- [ ] Score accuracy and witness minimality meet the targets in the table.
- [ ] `#guess` takes under 1 second in the editor for every puzzle at N = 2000.
- [ ] `eval_iff` and all of `Lang/` compile with no `sorry`.
- [ ] Three playtesters each solve at least 8 puzzles, with a median of 8 or fewer guesses per solve.

## Risks and open questions

The biggest risk is the M0 assumption about `omega`. It only affects the certificate, though, because wins are decided by the window procedure.

| Risk | Impact | Mitigation |
| --- | --- | --- |
| `omega` fails on `↔`, `∨` or nested `/` and `%` | Fewer certificates | The window procedure is the source of truth; split into two implications; accept "certificate unavailable" |
| The periodicity bound B is computed wrongly | Wrong verdicts | Property tests against brute force at a 20,000 radius; the lemma proof as a stretch goal |
| Interpreted `#eval` too slow in the editor | Latency over 1 second | `precompileModules := true`; lower N; cache inside-T strata at puzzle load |
| Plausible or Lean API changes | Build breaks | Pin versions; wrap Plausible in one adapter module |
| Large constants make the window huge | Exact check skipped | Literal limit of 10^6; window cap; validation keeps puzzles under 10^5 points |
| Score feels unintuitive for finite vs infinite sets | Player confusion | Show precision and recall; window size in the help text; playtest |
| Player inspects the hidden type with metaprogramming | Cheating | Accepted for the PoC; later, run the engine in a separate process |

**Open questions**

- [ ] Should guesses be limited by default, and if so to how many per difficulty?
- [ ] Is uniform on \[-R, R\] the right measure, or should small values weigh more?
- [ ] Should Nat be its own base type in the PoC, or stay as `x ≥ 0` sugar?
- [ ] Is the periodicity proof part of the PoC (a research contribution) or deferred?
- [ ] Should `#hint` cost a guess on every difficulty, or only on hard?

