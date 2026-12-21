/-
Non-vacuity check for the universal smooth-truncation clause of `KineticRiesz.thm_tagged`.

`KineticRiesz.thm_tagged` contains a clause quantified over a radial cutoff `χ`, a phase
cutoff `ψ`, a smooth truncation `Kl` of the kernel and a test family `φ`. This probe shows
that the four premises of that clause are jointly satisfiable, so the clause is not vacuous.
The witnesses are the library results `exists_isRadialCutoff`, `exists_isPhaseCutoff`,
`exists_isTestFamily` and the supplementary proof
`KineticRiesz.Impl.LaneE.exists_isSmoothTruncation` (file
`supplementary/nonvacuity/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.lean`).

The supplementary file is not part of the library build. Compile it first, then run the
probe with its output directory on the search path (see the README).
-/
import KineticRiesz.Frozen.LaneE.ExistsIsRadialCutoff
import KineticRiesz.Frozen.LaneE.ExistsIsPhaseCutoff
import KineticRiesz.Frozen.LaneE.ExistsIsTestFamily
import KineticRiesz.Frozen.LaneE.ThmTagged
import KineticRiesz.Impl.LaneE.ExistsIsSmoothTruncation

open Lean

def faConsts (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants
  | .thmInfo v => t ++ v.value.getUsedConstants
  | .opaqueInfo v => t ++ v.value.getUsedConstants
  | .inductInfo v => t ++ v.ctors.toArray
  | _ => t

def faWalk (env : Environment) (root : Name) : NameSet × Array Name × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut axs : Array Name := #[]
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some ci =>
      if let .axiomInfo _ := ci then axs := axs.push n
      for c in faConsts ci do
        unless seen.contains c do stack := stack.push c
  return (seen, axs, seen.size)

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal

def nvWalk (tag : String) (root : Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let (seen, axs, n) := faWalk env root
  logInfo m!"NV_WALK {tag} {root} consts={n} axioms={axs.qsort Name.lt} sorryAx={seen.contains ``sorryAx}"

def nvKdefeq (a b : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => pure r
  | .error e => throwKernelException e

-- (0) presence, kind and defining module of the constants used
run_meta do
  for n in [``KineticRiesz.Impl.LaneE.exists_isSmoothTruncation,
            ``KineticRiesz.exists_isRadialCutoff, ``KineticRiesz.exists_isPhaseCutoff,
            ``KineticRiesz.exists_isTestFamily, ``KineticRiesz.thm_tagged] do
    let env ← getEnv
    let some ci := env.find? n | throwError "NV_MISSING {n}"
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "defn" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | _ => "other"
    let modName := match env.getModuleIdxFor? n with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "current"
    logInfo m!"NV_CONST {n} kind={kind} levelParams={ci.levelParams} module={modName}"
  -- the unproved library placeholder of the same statement is not loaded by this probe
  logInfo m!"NV_ENV placeholder_KineticRiesz.exists_isSmoothTruncation_present={((← getEnv).find? `KineticRiesz.exists_isSmoothTruncation).isSome}"

-- (1) axioms of the supplementary proof
#print axioms KineticRiesz.Impl.LaneE.exists_isSmoothTruncation
run_cmd nvWalk "1.witness" ``KineticRiesz.Impl.LaneE.exists_isSmoothTruncation

namespace KineticRiesz
open Fluct

-- (2) the statement of `KineticRiesz.exists_isSmoothTruncation`, verbatim except for the name,
--     proved by the supplementary proof
theorem NonVacuity.exists_isSmoothTruncation {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl :=
  by exact KineticRiesz.Impl.LaneE.exists_isSmoothTruncation hK2 hKb hχ

-- (3) the four premise types of the clause of `thm_tagged` are jointly inhabited
theorem NonVacuity.tagged_clause_premises_inhabited {d : ℕ} (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hKb : KernelBounds s CK K) :
    ∃ (χ : Pos d → ℝ) (ψ : Phase d → ℝ) (Kl : ℕ → Pos d → Pos d)
      (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)),
      IsRadialCutoff χ ∧ IsPhaseCutoff ψ ∧ IsSmoothTruncation K χ Kl ∧ IsTestFamily ψ Kl φ :=
  let ⟨χ, hχ⟩ := exists_isRadialCutoff d
  let ⟨ψ, hψ⟩ := exists_isPhaseCutoff d
  let ⟨Kl, hKl⟩ := KineticRiesz.Impl.LaneE.exists_isSmoothTruncation hK2 hKb hχ
  let ⟨φ, hφ⟩ := exists_isTestFamily hψ hKl
  ⟨χ, ψ, Kl, φ, hχ, hψ, hKl, hφ⟩

-- (3b) the clause of the unchanged `thm_tagged`, applied to those witnesses
theorem NonVacuity.tagged_clause_applied {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k m : ℕ) (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0 : ℝ) T)
    (q : ℝ) (hq : (d : ℝ) < q) :
    True := by
  obtain ⟨f, Φ, -, -, Zf, -, -, ζN, -, devN, -, -, -, Ω, _, P, _, Z0, ζ, ab, -, -, -, -, hcl⟩ :=
    thm_tagged hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT k m tν htν q hq
  obtain ⟨χ, ψ, Kl, φ, hχ, hψ, hKl, hφ⟩ := NonVacuity.tagged_clause_premises_inhabited K hK2 s CK hKb
  have happ := hcl χ hχ ψ hψ Kl hKl φ hφ
  trivial

end KineticRiesz

-- (2) checks: axioms; type equal to the supplementary proof's type; negative controls
#print axioms KineticRiesz.NonVacuity.exists_isSmoothTruncation
run_cmd nvWalk "2.statement" ``KineticRiesz.NonVacuity.exists_isSmoothTruncation
run_meta do
  let env ← getEnv
  let some sc := env.find? ``KineticRiesz.NonVacuity.exists_isSmoothTruncation | throwError "no statement"
  let some im := env.find? ``KineticRiesz.Impl.LaneE.exists_isSmoothTruncation | throwError "no witness"
  let a := sc.type
  let b := im.type
  logInfo m!"NV_TYPE_STATEMENT {a}"
  logInfo m!"NV_TYPE_WITNESS {b}"
  logInfo m!"NV_2 levelParams statement={sc.levelParams} witness={im.levelParams} exprEq={a == b} hasFVar={a.hasFVar} hasMVar={a.hasMVar} hasSorry={a.hasSorry}"
  logInfo m!"NV_2 kernel_isDefEq(statement,witness)={← nvKdefeq a b} kernel_isDefEq(witness,statement)={← nvKdefeq b a}"
  -- negative control A: ∃ Kl, P Kl replaced by ∀ Kl, P Kl
  let negA ← Meta.forallTelescope a fun xs body => do
    unless body.isAppOfArity ``Exists 2 do throwError "NV_2 body not Exists: {body}"
    let lam := body.appArg!
    Meta.mkForallFVars xs (.forallE lam.bindingName! lam.bindingDomain! lam.bindingBody! .default)
  Meta.check negA
  logInfo m!"NV_2 negA(∃→∀) checked isProp={← Meta.isProp negA} kernel_isDefEq(statement,negA)={← nvKdefeq a negA} kernel_isDefEq(negA,witness)={← nvKdefeq negA b}"
  -- negative control B: IsSmoothTruncation K χ Kl replaced by its negation
  let negB ← Meta.forallTelescope a fun xs body => do
    let lam := body.appArg!
    let alt := mkApp2 body.getAppFn lam.bindingDomain! (.lam lam.bindingName! lam.bindingDomain! (mkNot lam.bindingBody!) .default)
    Meta.mkForallFVars xs alt
  Meta.check negB
  logInfo m!"NV_2 negB(P→¬P) checked isProp={← Meta.isProp negB} kernel_isDefEq(statement,negB)={← nvKdefeq a negB} kernel_isDefEq(negB,witness)={← nvKdefeq negB b}"

#print axioms KineticRiesz.NonVacuity.tagged_clause_premises_inhabited
run_cmd nvWalk "3.premises" ``KineticRiesz.NonVacuity.tagged_clause_premises_inhabited
#print axioms KineticRiesz.NonVacuity.tagged_clause_applied
run_cmd nvWalk "3b.applied" ``KineticRiesz.NonVacuity.tagged_clause_applied
#print axioms KineticRiesz.thm_tagged

-- (3c) mechanical comparison against the stored type of `KineticRiesz.thm_tagged`, with shared fvars
partial def nvDescend (e : Expr) (k : Expr → MetaM Unit) : MetaM Unit := do
  match e with
  | .mdata _ b => nvDescend b k
  | .letE _ _ v b _ => nvDescend (b.instantiate1 v) k
  | .forallE .. => k e
  | _ =>
    if e.isAppOfArity ``Exists 2 then
      let lam := e.appArg!
      Meta.withLocalDecl lam.bindingName! lam.bindingInfo! lam.bindingDomain! fun x =>
        nvDescend (lam.bindingBody!.instantiate1 x) k
    else if e.isAppOfArity ``And 2 then
      nvDescend e.appArg! k
    else throwError "NV_3c unexpected node {e}"

partial def nvClauseGo (j : Nat) (e : Expr) (names : Array Name) (fv prem : Array Expr)
    (k : Array Name → Array Expr → Array Expr → Expr → MetaM Unit) : MetaM Unit := do
  if j == 8 then k names fv prem e else
  let .forallE n dom b bi := e | throwError "NV_3c clause binder {j} not a forall: {e}"
  Meta.withLocalDecl n bi dom fun x => do
    let prem := if j % 2 == 1 then prem.push dom else prem
    let fv := if j % 2 == 0 then fv.push x else fv
    nvClauseGo (j+1) (b.instantiate1 x) (names.push n) fv prem k

run_meta do
  let env ← getEnv
  let some tg := env.find? ``KineticRiesz.thm_tagged | throwError "no thm_tagged"
  let some mine := env.find? ``KineticRiesz.NonVacuity.tagged_clause_premises_inhabited | throwError "no mine"
  Meta.forallTelescope tg.type fun xs body => do
    let xnames ← xs.mapM fun x => x.fvarId!.getUserName
    logInfo m!"NV_3c thm_tagged outer binders={xs.size} names={xnames}"
    let shared := #[xs[0]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[7]!]
    let mut t := mine.type
    let mut i := 0
    let mut doms : Array Bool := #[]
    for x in shared do
      let .forallE _ dom b _ := t | throwError "mine binder"
      doms := doms.push (dom.instantiateRevRange 0 i shared == (← Meta.inferType x))
      t := b
      i := i + 1
    logInfo m!"NV_3c binder domains of (d K hK2 s CK hKb) == thm_tagged's: {doms}"
    let mineBody ← Meta.instantiateForall mine.type shared
    nvDescend body fun cl =>
      nvClauseGo 0 cl #[] #[] #[] fun names fv prem rest => do
        logInfo m!"NV_3c clause binder names={names}; remaining binder: {rest.bindingName!} : {rest.bindingDomain!}"
        let mut e := mineBody
        let mut wres : Array Bool := #[]
        for x in fv do
          unless e.isAppOfArity ``Exists 2 do throwError "mine not Exists"
          let lam := e.appArg!
          wres := wres.push (lam.bindingDomain! == (← Meta.inferType x))
          e := lam.bindingBody!.instantiate1 x
        let mut mineP : Array Expr := #[]
        for _ in [0:3] do
          unless e.isAppOfArity ``And 2 do throwError "mine not And"
          mineP := mineP.push e.appFn!.appArg!
          e := e.appArg!
        mineP := mineP.push e
        let mut res : Array (Bool × Bool) := #[]
        for (p, q) in prem.zip mineP do
          res := res.push (p == q, ← nvKdefeq p q)
        logInfo m!"NV_3c witness binder types (χ ψ Kl φ) Expr== thm_tagged's: {wres}"
        logInfo m!"NV_3c thm_tagged premise domains = {prem}"
        logInfo m!"NV_3c probe premise conjuncts    = {mineP}"
        logInfo m!"NV_3c per-premise (Expr==, kernel isDefEq) = {res}"
        logInfo m!"NV_3c negctl prem[0]==mineP[1]: {prem[0]! == mineP[1]!} kernel(prem[2],mineP[3])={← nvKdefeq prem[2]! mineP[3]!}"
