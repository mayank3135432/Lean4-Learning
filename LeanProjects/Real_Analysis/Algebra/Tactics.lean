import Lean
import LeanProjects.Real_Analysis.Algebra.RingNorm

/-!
# Home-made tactics: `oring` and `olinarith`

Since we do not use Mathlib, we have no `ring` or `linarith`.  We build our own, by
reflection, on top of the verified normaliser of `RingNorm.lean`.

* `oring` proves an equation `lhs = rhs` in any `OrderedField` by reifying both sides
  into `RExpr`s, normalising, and appealing to `RExpr.eq_of_norm_eq`.
  Atoms are arbitrary subterms (e.g. `f x`, `|x|`, `x⁻¹`); numerals, `+ - * ⁻¹ /`
  by numerals and `^` by literal exponents are interpreted.

* `olinarith` proves goals `a ≤ b`, `a < b`, `a = b`, `False` (and `≥ >`) from the
  linear hypotheses in context (plus extra terms `olinarith [h₁, h₂]`).  It negates the
  goal, turns every hypothesis into `0 ≤ p` / `0 < p`, and runs Fourier–Motzkin
  elimination (non-linear monomials are treated as opaque variables).  The certificate
  it finds — a non-negative combination `∑ kᵢ pᵢ` normalising to a negative constant —
  is re-checked by the kernel via `lin_contra_le` / `lin_contra_lt`.
-/

open Lean Meta Elab Tactic

namespace RealAnalysis.Tac

/-- The `Expr` that constructs a given `RExpr`. -/
def RExpr.toExpr : RExpr → Expr
  | .atom i => mkApp (mkConst ``RExpr.atom) (mkNatLit i)
  | .num n => mkApp (mkConst ``RExpr.num) (mkNatLit n)
  | .add a b => mkApp2 (mkConst ``RExpr.add) a.toExpr b.toExpr
  | .mul a b => mkApp2 (mkConst ``RExpr.mul) a.toExpr b.toExpr
  | .sub a b => mkApp2 (mkConst ``RExpr.sub) a.toExpr b.toExpr
  | .neg a => mkApp (mkConst ``RExpr.neg) a.toExpr
  | .pow a n => mkApp2 (mkConst ``RExpr.pow) a.toExpr (mkNatLit n)
  | .inv n => mkApp (mkConst ``RExpr.inv) (mkNatLit n)
  | .divNum a n => mkApp2 (mkConst ``RExpr.divNum) a.toExpr (mkNatLit n)

def showMono (m : Mono) : String :=
  if m.isEmpty then "1" else
  String.intercalate "*" <| (m.zipIdx.filter (·.1 != 0)).map fun (e, i) =>
    if e == 1 then s!"x{i}" else s!"x{i}^{e}"

def showPoly (p : Poly) : String :=
  if p.isEmpty then "0" else
  String.intercalate " + " <| p.map fun (q, m) => s!"({q})·{showMono m}"

abbrev ReifyM := StateRefT (Array Expr) MetaM

def atomIdx (e : Expr) : ReifyM Nat := do
  let atoms ← get
  for h : i in [:atoms.size] do
    if ← withReducible (isDefEq atoms[i] e) then return i
  set (atoms.push e)
  return atoms.size

/-- Recognise a numeral: `OfNat.ofNat n` or `((n : ℕ) : α)` with `n` a literal. -/
def numeral? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit? <|> n.nat?
  | (``Nat.cast, #[_, _, n]) => n.nat? <|> n.rawNatLit?
  | _ => none

partial def reify (e : Expr) : ReifyM RExpr := do
  let e := e.consumeMData.headBeta
  -- look through `let`-bound local definitions (possibly applied)
  let fn := e.getAppFn
  if fn.isFVar then
    if let some v ← fn.fvarId!.getValue? then return ← reify (v.beta e.getAppArgs)
  if let some n := numeral? e then return .num n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify a) (← reify b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reify a) (← reify b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reify a) (← reify b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reify a)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    match numeral? b.consumeMData with
    | some n => return .divNum (← reify a) n
    | none => return .mul (← reify a) (.atom (← atomIdx (← mkAppM ``Inv.inv #[b])))
  | (``Inv.inv, #[_, _, a]) =>
    match numeral? a.consumeMData with
    | some n => return .inv n
    | none => return .atom (← atomIdx e)
  | (``HPow.hPow, #[_, ty, _, _, a, n]) =>
    if ty.isConstOf ``Nat then
      let n ← instantiateMVars n
      match n.nat? <|> n.rawNatLit? with
      | some k => return .pow (← reify a) k
      | none => return .atom (← atomIdx e)
    else return .atom (← atomIdx e)
  | _ => return .atom (← atomIdx e)

/-- Build a proof of `lhs = rhs` (both of type `α`), or fail. -/
def proveEq (α inst lhs rhs : Expr) : MetaM Expr := do
  let ((e₁, e₂), atoms) ← (do
      let a ← reify lhs
      let b ← reify rhs
      return (a, b) : ReifyM _).run #[]
  let n₁ := e₁.norm
  let n₂ := e₂.norm
  if n₁ != n₂ then
    throwError "oring failed: normal forms differ\n  lhs: {showPoly n₁}\n  rhs: {showPoly n₂}\n  atoms: {atoms}"
  let xs ← mkListLit α atoms.toList
  let e₁' := e₁.toExpr
  let e₂' := e₂.toExpr
  let hnorm ← mkEqRefl (mkApp (mkConst ``RExpr.norm) e₁')
  return mkAppN (mkConst ``RExpr.eq_of_norm_eq) #[α, inst, xs, e₁', e₂', hnorm]

/-- `oring` closes goals `lhs = rhs` that hold in every ordered field (in fact, in
every commutative ring, with numeric denominators allowed). -/
elab "oring" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.consumeMData.eq? | throwError "oring: goal is not an equality"
  let inst ← synthInstance (mkApp (mkConst ``OrderedField) α)
  let pf ← proveEq α inst lhs rhs
  unless ← isDefEq (← inferType pf) tgt do
    throwError "oring: internal error (reified terms are not defeq to the goal)"
  goal.assign pf
  replaceMainGoal []

/-! ### `olinarith` -/

structure Hyp where
  pf : Expr
  strict : Bool
  p : Expr
deriving Inhabited

instance : Inhabited QC := ⟨QC.zero⟩

/-- Rewrite `a ≥ b` / `a > b` as `b ≤ a` / `b < a` (syntactically). -/
def unfoldGe (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  match e.getAppFnArgs with
  | (``GE.ge, #[β, i, a, b]) => mkAppN (mkConst ``LE.le e.getAppFn.constLevels!) #[β, i, b, a]
  | (``GT.gt, #[β, i, a, b]) => mkAppN (mkConst ``LT.lt e.getAppFn.constLevels!) #[β, i, b, a]
  | _ => e

/-- Turn a proof of a comparison into hypotheses `0 ≤ p` / `0 < p` over `α`. -/
def toHyps (α : Expr) (pf : Expr) : MetaM (List Hyp) := do
  let ty := unfoldGe (← instantiateMVars (← inferType pf))
  let mk (lem : Name) (strict : Bool) : MetaM (List Hyp) := do
    try
      let q ← mkAppM lem #[pf]
      let qty ← instantiateMVars (← inferType q)
      return [{ pf := q, strict, p := qty.appArg! }]
    catch _ => return []
  let sameTy (β : Expr) : MetaM Bool := withNewMCtxDepth (isDefEq β α)
  match ty.getAppFnArgs with
  | (``LE.le, #[β, _, _, _]) => if ← sameTy β then mk ``lin_le false else return []
  | (``LT.lt, #[β, _, _, _]) => if ← sameTy β then mk ``lin_lt true else return []
  | (``Eq, #[β, _, _]) =>
    if ← sameTy β then return (← mk ``lin_eq₁ false) ++ (← mk ``lin_eq₂ false) else return []
  | (``Not, #[q]) =>
    match (unfoldGe q).getAppFnArgs with
    | (``LE.le, #[β, _, _, _]) => if ← sameTy β then mk ``lin_nle true else return []
    | (``LT.lt, #[β, _, _, _]) => if ← sameTy β then mk ``lin_nlt false else return []
    | _ => return []
  | _ => return []

/-- The type of the compared objects, if `ty` is a comparison. -/
def cmpType? (ty : Expr) : MetaM (Option Expr) := do
  let ty := unfoldGe ty
  match ty.getAppFnArgs with
  | (``LE.le, #[β, _, _, _]) => return some β
  | (``LT.lt, #[β, _, _, _]) => return some β
  | (``Eq, #[β, _, _]) => return some β
  | (``Not, #[q]) =>
    match (unfoldGe q).getAppFnArgs with
    | (``LE.le, #[β, _, _, _]) => return some β
    | (``LT.lt, #[β, _, _, _]) => return some β
    | _ => return none
  | _ => return none

/-- A linear combination of hypotheses, with its normalised value. -/
structure Comb where
  poly : Poly
  strict : Bool
  cert : List (Nat × QC)

def polyScale (c : QC) (p : Poly) : Poly := polyMul (polyConst c) p

def coeffOf (p : Poly) (m : Mono) : QC :=
  match p.find? (·.2 == m) with
  | some t => t.1
  | none => QC.zero

def Comb.isContra (c : Comb) : Bool :=
  if c.poly.all (·.2 == []) then
    let q := match c.poly with
      | [] => QC.zero
      | t :: _ => t.1
    q.num < 0 || (q.num == 0 && c.strict)
  else false

def combine (a : QC) (c₁ : Comb) (b : QC) (c₂ : Comb) : Comb :=
  { poly := polyAdd (polyScale a c₁.poly) (polyScale b c₂.poly)
    strict := c₁.strict || c₂.strict
    cert := c₁.cert.map (fun (i, q) => (i, QC.mul a q)) ++ c₂.cert.map (fun (i, q) => (i, QC.mul b q)) }

def varsOf (cs : Array Comb) : List Mono := Id.run do
  let mut vs : List Mono := []
  for c in cs do
    for (_, m) in c.poly do
      if m != [] && !vs.contains m then vs := m :: vs
  return vs

/-- Fourier–Motzkin elimination; returns a contradictory combination if one is found. -/
partial def fourierMotzkin (cs : Array Comb) (fuel : Nat) : Option Comb :=
  match cs.find? (·.isContra) with
  | some c => some c
  | none =>
    if fuel == 0 then none else
    let vs := varsOf cs
    if vs.isEmpty then none else
    let score (v : Mono) : Nat :=
      let pos := (cs.filter fun c => (coeffOf c.poly v).num > 0).size
      let neg := (cs.filter fun c => (coeffOf c.poly v).num < 0).size
      pos * neg
    let v := vs.foldl (fun best w => if score w < score best then w else best) vs.head!
    let pos := cs.filter fun c => (coeffOf c.poly v).num > 0
    let neg := cs.filter fun c => (coeffOf c.poly v).num < 0
    let zero := cs.filter fun c => (coeffOf c.poly v).num == 0
    let new := Id.run do
      let mut acc := zero
      for p in pos do
        for n in neg do
          let a := coeffOf p.poly v
          let b := coeffOf n.poly v
          acc := acc.push (combine (QC.neg b) p a n)
      return acc
    if new.size > 4000 then none else fourierMotzkin new (fuel - 1)

def lcmList (l : List Nat) : Nat := l.foldl Nat.lcm 1

/-- Try to derive `False` from hypotheses over the type `α`. -/
def linarithCore (α : Expr) (facts : List Expr) : MetaM (Option Expr) := do
  let some inst ← (try some <$> synthInstance (mkApp (mkConst ``OrderedField) α) catch _ => pure none)
    | return none
  let mut hyps : Array Hyp := #[]
  for f in facts do
    for h in ← toHyps α f do
      hyps := hyps.push h
  if hyps.isEmpty then return none
  -- normalise every hypothesis
  let (polys, _) ← (hyps.mapM fun h => do return (← reify h.p).norm : ReifyM _).run #[]
  let combs : Array Comb := (hyps.zip polys).mapIdx fun i (h, p) =>
    { poly := p, strict := h.strict, cert := [(i, QC.one)] }
  let some c := fourierMotzkin combs 30 | return none
  -- aggregate the certificate
  let mut mult : Array QC := Array.replicate hyps.size QC.zero
  for (i, q) in c.cert do
    mult := mult.set! i (QC.add mult[i]! q)
  let D := lcmList (mult.toList.map (·.den))
  let ks : Array Nat := mult.map fun q => (q.num * ((D / q.den : Nat) : Int)).toNat
  -- build `0 ≤ ∑ kᵢ pᵢ` (or `<`)
  let mut acc : Option (Expr × Bool) := none
  for i in [:hyps.size] do
    let k := ks[i]!
    if k == 0 then continue
    let h := hyps[i]!
    let term ← if h.strict then
        mkAppM ``lin_mul_pos #[mkNatLit k, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit k]), h.pf]
      else mkAppM ``lin_mul_nonneg #[mkNatLit k, h.pf]
    acc ← match acc with
      | none => pure (some (term, h.strict))
      | some (a, s) =>
        let lem := match s, h.strict with
          | false, false => ``lin_add_nn
          | true, false => ``lin_add_pn
          | false, true => ``lin_add_np
          | true, true => ``lin_add_pp
        pure (some (← mkAppM lem #[a, term], s || h.strict))
  let some (hS, strict) := acc | return none
  let S := (← instantiateMVars (← inferType hS)).appArg!
  let (eS, atoms) ← (reify S : ReifyM _).run #[]
  let nS := eS.norm
  unless nS.all (·.2 == []) do return none
  let cst := match nS with
    | [] => QC.zero
    | t :: _ => t.1
  let n := (-cst.num).toNat
  let d := cst.den
  let target := RExpr.neg (RExpr.divNum (RExpr.num n) d)
  unless target.norm == nS do return none
  let xs ← mkListLit α atoms.toList
  let hnorm ← mkEqRefl (mkApp (mkConst ``RExpr.norm) eS.toExpr)
  let dpos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d])
  if strict then
    return some (mkAppN (mkConst ``lin_contra_lt) #[α, inst, xs, eS.toExpr, mkNatLit n, mkNatLit d, hS, hnorm])
  else
    if n == 0 then return none
    let npos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit n])
    return some (mkAppN (mkConst ``lin_contra_le)
      #[α, inst, xs, eS.toExpr, mkNatLit n, mkNatLit d, hS, hnorm, npos, dpos])

/-- Split proofs of conjunctions into their components (recursively). -/
partial def splitAnds (pf : Expr) : MetaM (List Expr) := do
  let ty := (← instantiateMVars (← inferType pf)).consumeMData.headBeta
  match ty.getAppFnArgs with
  | (``And, #[_, _]) =>
    return (← splitAnds (← mkAppM ``And.left #[pf])) ++ (← splitAnds (← mkAppM ``And.right #[pf]))
  | _ => return [pf]

/-- Close a `False` goal using linear arithmetic over the hypotheses. -/
def linarithFalse (extra : Array Expr) (αhint : Option Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let mut facts : List Expr := []
  for e in extra do
    facts := facts ++ (← splitAnds e)
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    for f in ← splitAnds d.toExpr do
      if (← cmpType? (← instantiateMVars (← inferType f))).isSome then facts := facts ++ [f]
  -- candidate carrier types
  let mut tys : Array Expr := #[]
  if let some α := αhint then tys := tys.push α
  for f in facts do
    if let some β ← cmpType? (← instantiateMVars (← inferType f)) then
      unless ← tys.anyM (fun t => withNewMCtxDepth (isDefEq t β)) do tys := tys.push β
  for α in tys do
    if let some pf ← linarithCore α facts then
      goal.assign pf
      replaceMainGoal []
      return
  throwError "olinarith failed to find a contradiction"

def olinarithGoal (extra : Array Expr) : TacticM Unit := withMainContext do
  let tgt := unfoldGe (← instantiateMVars (← getMainTarget))
  match tgt.getAppFnArgs with
  | (``Eq, #[α, _, _]) =>
    evalTactic (← `(tactic| refine RealAnalysis.le_antisymm ?_ ?_))
    let gs ← getGoals
    for g in gs do
      setGoals [g]
      evalTactic (← `(tactic| refine RealAnalysis.not_lt.mp (fun _h => ?_)))
      linarithFalse extra (some α)
  | (``LE.le, #[α, _, _, _]) =>
    evalTactic (← `(tactic| refine RealAnalysis.not_lt.mp (fun _h => ?_)))
    linarithFalse extra (some α)
  | (``LT.lt, #[α, _, _, _]) =>
    evalTactic (← `(tactic| refine RealAnalysis.not_le.mp (fun _h => ?_)))
    linarithFalse extra (some α)
  | (``False, _) => linarithFalse extra none
  | (``Not, _) =>
    evalTactic (← `(tactic| intro _h))
    linarithFalse extra none
  | _ =>
    evalTactic (← `(tactic| exfalso))
    linarithFalse extra none

syntax (name := olinarithStx) "olinarith" (" [" term,* "]")? : tactic

@[tactic olinarithStx] def evalOlinarith : Tactic := fun stx => do
  let extra ← match stx[1].getOptional? with
    | some args =>
      withMainContext do
        args[1].getSepArgs.mapM fun t => do
          let e ← Tactic.elabTerm t none
          instantiateMVars e
    | none => pure #[]
  olinarithGoal extra

end RealAnalysis.Tac
