module

public import KineticRiesz.Impl.LaneG.FailFiv5VarExport
public import KineticRiesz.Impl.LaneG.FailEntTide
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc

/-!
# th:failure (iv), Fiv5 [CHART-PKG] / [CHART-LOWER] split statements (lane F)

Definitions only (`Prop`-valued). The two blocks below are byte-copies (tools/gen_LowerSplit.py) of
Workers/F/shared/CHARTPKG_SPLIT.lean.txt (766ba064) and Workers/F/shared/CHART_LOWER_SPLIT.lean.txt (16527d73),
(one comment word reworded for LANES 49), plus the one proved composition `chartPkg_of_flowCD_lower` of the former. Author F; reviewer R.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

-- CHARTPKG_SPLIT v1 (2026-12-15, lane F = Fiv5 lead; reviewer B). Coordinator request: parallelise [CHART-PKG] (FIV5_IFACES v3.1).
-- Every statement below elaborates verbatim (probe Workers/F/probes/chartpkg/ChartPkgSplit_*.lean, against staged modules).
-- [CHART-PKG] and [5e-TIDE] bodies are BYTE-COPIED from shared/FIV5_IFACES.lean.txt v3.1 (db58df44) by script
-- (pkg_body sha 05f6c786…, 1000 bytes; tide_body sha f9b6340d…, 1283 bytes).
--
-- SPLIT ([CHART-PKG] = (a) all-direction first variation, (b) eq:Glog, (c) C² flow on U, (d) D² bound on U, (e) sign/assembly):
--   [GLOG]       (b)      NEW OWNER (dispatch). eq:Glog for the I1-C2 witness in the chart coordinate w.
--   [FLOW-CD]    (c)+(d)  NEW OWNER (dispatch). Open patch U ⊇ N^-4-thickening of fiv5S, fiv5F is C² on U, ‖D²fiv5F‖ ≤ N^b on U.
--   [CHART-LOWER] (a)+(e)+5f instance: F. Inverse-derivative bound on fiv5S. F's node is  GLOG → 5e-TIDE → CHART-LOWER
--                (CHART-VAR is proved and staged, R298, so it is used unconditionally, not as a premise).
--   Composition (PROVED below, chartPkg_of_flowCD_lower): FLOW-CD → CHART-LOWER → CHART-PKG.
--
-- (b) SOURCE CHECK (l.6526-6536): "Replace w locally by W = y'(h). This is a change with derivative tending uniformly to the
--   identity by eq:tails and the derivative estimates following it. … denote the isolated position y(h) in these coordinates
--   by G(W). We have eq:Glog DG = h(I+o(1)), |D²G| ≤ C N^10 h. This follows from eq:logcrude, |y(h)| ≤ Ch and the inverse
--   derivative formula." With W(w) = y'(σh) and y(w) = y(σh) (isolated pair, chart parameter chartK σ … w), the inverse
--   derivative formula is DG(W(w)) = Dy(w) DW(w)⁻¹. So DG = σh(I + o(1)) ⟺ ‖Dy − σh·DW‖ = o(h) given DW = I + o(1).
--   [GLOG] states exactly these two facts (clause 1: DW → id; clause 2: Dy − σh DW = o(h)), uniformly, eventually in n.
--   Sign: for σ = 1 the time is +h and n₊ = w/‖w‖ (pairNPlus_chartK); for σ = −1 the time is −h and n₋ = w/‖w‖
--   (pairNMinus_chartK); in both cases p n_σ = w, so DW → id (not −id), and y(σh)/(σh) → p n_σ gives Dy ≈ σh·DW.
--   Expected proof: staged I1C2.Psi_tails (conjuncts 3, 4: fderiv in q = (p, A, B) of y'(t) and of t⁻¹ y(t) are ε-close to
--   fderiv of q ↦ p n_σ(q), for c h ≤ |t| ≤ h, uniformly on K) composed with the chart w ↦ (‖w‖, A(w), B(w)) (chain rule;
--   ‖D chart‖ bounded on the cap ‖w/‖w‖ − e_σ‖ ≤ 1/2, p in the compact projection of K), and p n_σ(chartK σ … w) = w.
--   |D²G| ≤ C N^10 h is NOT needed (route deviation, to be recorded in PROOF_ROUTE_DEVIATIONS by F): F's elimination uses the
--   linear row operation Λ := Dy(w) DW(w)⁻¹ = DG(W) at the ISOLATED W, on DF(z) itself, instead of the nonlinear output change
--   Y ↦ Y − G(Y'(h)) (which evaluates DG at Y'(h) and needs D²G to compare). Λ is determinant-one-compatible: ‖DF v‖ ≥
--   ‖rowop(DF) v‖/(1 + ‖Λ‖). The isolated part of R₁ cancels exactly in the w directions and vanishes in the (C_j, P_j)
--   directions (the isolated half difference of pair 0 depends only on w), so R₁ = ∂e(σh) − Λ ∂e'(σh) (5d-3 differentiated).
--   No headline or interface statement changes.
--
-- (c)+(d) SOURCE (l.6545-6551, 6693-6694): "In the following bounds derivatives are in the variables eq:vars … They hold on
--   slightly enlarged parameter sets with separations > 4B. For each pair the position and velocity errors of eq:motion and their
--   first two derivatives are bounded by C N^200 t² and C N^200 t" and "Its second derivatives are polynomially bounded on the
--   enlarged patches by the preceding estimates." [FLOW-CD] fixes nothing about U beyond what [CHART-PKG] needs (U is
--   existential; the owner may take e.g. U = thickening (2 N^-4) (fiv5S …)); b is uniform as in [CHART-PKG].
--   Available staged inputs: FailFiv5VarSmooth.contDiffAt_chartZ (C² of the chart map), FailFiv5VarFlow (first variation and
--   fderiv clauses along x), FailFlowE2Inst.var2_bound_logcrude (E2 comparison, 5d-2; staging requested), FailFlowE1Inst,
--   FailFlowLocal.exactFlowAt_eq_of_icc, I1C2 contDiffOn_Psi / Psi_crude (j ≤ 2), PerturbAssemble (motion on [-h,h]).

namespace KineticRiesz.Impl.LaneG.FailEnt.ChartPkgSplit

-- [CHART-PKG] v3.1 body, byte-copied.
def ChartPkgP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ a b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∃ U : Set (Fin (2 * d * k) → ℝ),
      IsOpen U ∧ fiv5S hk l σ ρ pr K R δa ⊆ U ∧
      Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ⊆ U ∧
      ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) U ∧
      (∀ z ∈ fiv5S hk l σ ρ pr K R δa, ∀ v,
        (((2 * n : ℕ) : ℝ)) ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ (fiv5F lam 1000 hkn hk l σ ρ pr pat) z v‖) ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) z‖ ≤ (((2 * n : ℕ) : ℝ)) ^ b)

-- [5e-TIDE] v3.1 body, byte-copied (D's node; consumed by F's CHART-LOWER).
def ChartTideP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa, ∀ ξ : Pos d,
      ‖fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) +
          (lam * stepH 1000 (2 * n) ^ 2 / ((2 * n : ℕ) : ℝ)) •
            tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
        ε * (stepH 1000 (2 * n) ^ 2 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖ ∧
      ‖fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) z
            ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ) +
          (σ * lam * stepH 1000 (2 * n) ^ 3 / (3 * ((2 * n : ℕ) : ℝ))) •
            tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ‖ ≤
        ε * (stepH 1000 (2 * n) ^ 3 / ((2 * n : ℕ) : ℝ)) * ‖ξ‖

-- [GLOG] (b): eq:Glog for the I1-C2 witness in the chart coordinate w (source l.6526-6536). New owner.
def GlogP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : Set (PairParam d), IsCompact K → (∀ κ ∈ K, IsPairParamDomain 0 κ) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ pr : ℝ × ℝ × Pos d,
    ‖pr.2.2‖ = 1 → inner ℝ pr.2.2 (capRef d σ) = 0 → ∀ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 →
    chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w ∈ K →
      ‖fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).2) w -
        ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε ∧
      ‖fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).1) w -
        (σ * stepH 1000 (2 * n)) • fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * stepH 1000 (2 * n)) 0).2) w‖ ≤
        ε * stepH 1000 (2 * n)

-- [FLOW-CD] (c)+(d): open patch, C² of the output map on it, polynomial second derivative on it. New owner.
def FlowCDP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∃ U : Set (Fin (2 * d * k) → ℝ),
      IsOpen U ∧ fiv5S hk l σ ρ pr K R δa ⊆ U ∧
      Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ⊆ U ∧
      ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) U ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) z‖ ≤ (((2 * n : ℕ) : ℝ)) ^ b)

-- [CHART-LOWER] (a)+(e)+5f instance: inverse-derivative bound on the restricted set. F's node: GlogP d → ChartTideP d → this.
def ChartLowerP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ a : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∀ z ∈ fiv5S hk l σ ρ pr K R δa, ∀ v,
      (((2 * n : ℕ) : ℝ)) ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ (fiv5F lam 1000 hkn hk l σ ρ pr pat) z v‖

-- F's node statement (to be proved by F; recorded here for the reviewer).
example (d : ℕ) : Prop := GlogP d → ChartTideP d → ChartLowerP d

/-- Composition (PROVED): [CHART-PKG] from [FLOW-CD] and [CHART-LOWER]. -/
theorem chartPkg_of_flowCD_lower (d : ℕ) (hCD : FlowCDP d) (hLow : ChartLowerP d) : ChartPkgP d := by
  unfold FlowCDP at hCD
  unfold ChartLowerP at hLow
  unfold ChartPkgP
  intro hd lam hlam k hk K hK hdom R δa hδa
  obtain ⟨b, hb⟩ := hCD hd lam hlam k hk K hK hdom R δa hδa
  obtain ⟨a, ha⟩ := hLow hd lam hlam k hk K hK hdom R δa hδa
  refine ⟨a, b, ?_⟩
  filter_upwards [ha, hb] with n ha hb
  intro hkn l hl σ hσ ρ pr pat
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := hb hkn l hl σ hσ ρ pr pat
  exact ⟨U, h1, h2, h3, h4, ha hkn l hl σ hσ ρ pr pat, h5⟩

end KineticRiesz.Impl.LaneG.FailEnt.ChartPkgSplit

-- CHART_LOWER_SPLIT v1 (2026-12-15, lane F = Fiv5 lead; reviewer R). Coordinator request: parallelise [CHART-LOWER] L2-L5.
-- Plan: notes/CHART_LOWER_PLAN.txt (route PRD-77). Node: GlogP d → ChartTideP d → ChartLowerP d (CHARTPKG_SPLIT 766ba064).
-- Every def below elaborates verbatim (probe Workers/F/probes/chartlower/ChartLowerSplit_*.lean = header + CHARTPKG_SPLIT
-- 766ba064 verbatim + this text verbatim, against staged modules). Each piece is a `Prop`; a piece is DONE when a theorem whose
-- type is that Prop (for every d, binders curried in order) is proved placeholder-free with standard axioms. Texts FROZEN once published.
-- Extra opens beyond CHARTPKG_SPLIT's probe: none (intField is written Perturb.intField; IntNoColl, chartW, zetaL are FailEnt).
-- Imports for the pieces: FailFiv5VarExport (staged R298; gives chartW, contDiffAt_chartZ, chart_var_flow, chart_e1) and
-- FailEntTide (tideVec). L1 FailFiv5LowerAbs (R317) is used only by L6.
--
-- NOTATION (comments only). N = 2n, h = stepH 1000 N. Iso motion at chart point z' and time t:
--   g z' t := grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t        (chartZ z' = g z' 0, chartZ_eq_grpConfig)
--   ζ̂ t    := fderiv ℝ (fun z' => g z' t) z ζ          (isolated variation in the chart direction ζ ∈ Fiv5In d k)
--   j0, j1  := finProdFinEquiv (0, ⟨0,_⟩), finProdFinEquiv (1, ⟨0,_⟩)   (the two members of pair 0)
-- Blocks of D fiv5Out z (u = (ζ.1, ζ.2.1), v = ζ.2.2; X-part = (o.1, o.2.1, o.2.2.1), Y = o.2.2.2):
--   A u = X-part, B v = X-part, R u = Y − Λ Y' with Λ := Dy ∘ DW⁻¹ (Dy, DW: fderiv in w of (Ψ (chartK … w) (σh) 0).1, .2).
--
-- PIECES (owner / statement):
--   L2 [F]      ChartVarFlowGenP : all-direction first variation along the exact motion + D fiv5Out z ζ = readout of v(σh).
--   L3 [lane S] IsoVarFormulaP   : explicit ζ̂ t (translations/boosts + pair-0 internal D_w Ψ), pair-0 readouts.
--               IsoVarOdeP       : ζ̂ solves the isolated variational equation along g z (every t), g z t internally collision-free.
--               IsoALowerP       : A_iso lower bound ‖ζ‖ ≤ 4 ‖X-part of readout of ζ̂ s‖ given ‖ξ‖ ≤ 2 ‖DW ξ‖ (|s| ≤ 1, ζ.2.2 = 0);
--                                 equivalently (L1 exists_leftInv_of_lower) a left inverse of A_iso of norm ≤ 4.
--   L4 [F]      ChartE1GenP      : E1 in every direction, |v − ζ̂| ≤ C N^50 t² ‖ζ‖, |v̇ − ζ̂̇| ≤ C N^50 |t| ‖ζ‖
--               (built with IsoVarFormulaP/IsoVarOdeP as premises until L3 lands).
--   L5 [lane O] ChartRelVarP     : differentiated relative comparison for pair 0 (pair_rel_var_bound):
--               |∂e(t)| ≤ C N^100 h t² ‖ζ‖, |∂e'(t)| ≤ C N^100 h |t| ‖ζ‖, ∂e = (v − ζ̂)_{j0} − (v − ζ̂)_{j1};
--               inputs: motion bound (Cst N^20) and the L4 conclusion (C₁ N^50) as hypotheses. At t = σh: ‖R‖ ≤ C N^100 h³.
--   L6 [F]      ChartLowerAsmP   : GlogP d → ChartTideP d → ChartLowerP d (CHARTPKG_SPLIT defs; L1-L5 used as proved facts).
-- Exponents 50 and 100 carry slack over the plan's N^22 / N^40 (the L6 budget tolerates any exponents ≪ 1000, h = N^-1000);
-- this only weakens what L4/L5 must prove.
--
-- L6 ASSEMBLY (proof sketch, F). Fix z ∈ fiv5SIn, x from chart_motion, ζ. L2: v with D fiv5Out z ζ = readout v(σh).
--   A − A_iso, B: L4 at t = σh (B: ζ = (0,0,ξ), X-part of readout ζ̂ = 0 by IsoVarFormulaP). Lower bound of A: IsoALowerP with
--   GlogP clause 1 (ε ≤ 1/2) minus L4 ⇒ ‖ζ‖/8 ≤ ‖A u‖ ⇒ Ainv (L1). R u = pairPos(v − ζ̂)(σh) − Λ pairVel(v − ζ̂)(σh) because the
--   iso readouts are Dy ζw and DW ζw (IsoVarFormulaP) and Λ DW = Dy; L5 ⇒ ‖R‖ ≤ C N^100 h³(1 + ‖Λ‖/h). hP, hQ from ChartTideP
--   (component fderiv via L2 differentiability), hG from GlogP (‖Λ − σh id‖ ≤ 2εh), hD/hDw from fiv5SIn, schur_tide_lower_sign
--   (σ = ±1), rowop_lower, fiv5F_lower_of_out ⇒ N^-a.

namespace KineticRiesz.Impl.LaneG.FailEnt.ChartLowerSplit

-- L2 [F]: all-direction first variation (generalises the staged FailFiv5VarFlow.chart_var_flow from (0,0,ξ) to every ζ).
def ChartVarFlowGenP (d : ℕ) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n k : ℕ, ∀ (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) (z : Fiv5In d k),
    0 < pr.1 → z.2.1 ≠ 0 → ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 → ∀ x : ℝ → Config d (2 * n),
    IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x →
    DifferentiableAt ℝ (fiv5Out lam 1000 hkn hk l σ ρ pr pat) z ∧
    ∀ ζ : Fiv5In d k, ∃ v : ℝ → Config d (2 * n),
      v 0 = fderiv ℝ (chartZ lam l σ ρ pr) z ζ ∧
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) ∧
      fderiv ℝ (fiv5Out lam 1000 hkn hk l σ ρ pr pat) z ζ =
        (((((1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 +
              (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)),
            ((1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 +
              (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2))),
          (fun j : Fin (k - 2) =>
            v (σ * stepH 1000 (2 * n)) (finProdFinEquiv (pat j, (⟨j.val + 1, by omega⟩ : Fin n)))),
          (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
              (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2),
          (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
              (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)) : Fiv5Out d k)

-- L3a [lane S]: the isolated variation, explicitly. Member a of group i moves by the translation/boost of group i
-- (chart coordinates: (C_i, P_i) for i < k-1, C_l for i = l, nothing else) plus, for pair 0, D_w of the I1-C2 witness.
-- Pair-0 half differences of ζ̂ t are D_w of Ψ's member-0 position/velocity (member 1 is the negative, pairConfig).
def IsoVarFormulaP (d : ℕ) : Prop :=
  ∀ lam : ℝ, ∀ n k : ℕ, ∀ (hn : 0 < n) (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k), 0 < pr.1 → z.2.1 ≠ 0 → ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 → ∀ t : ℝ,
    DifferentiableAt ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ∧
    (∀ (ζ : Fiv5In d k) (a : Fin 2) (i : Fin n),
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
          (finProdFinEquiv (a, i)) =
        ((if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0) +
            t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
            (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
                (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z.2.1 ζ.2.1 else 0),
          (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
            (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
                (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z.2.1 ζ.2.1 else 0))) ∧
    ∀ ζ : Fiv5In d k,
      (1 / 2 : ℝ) • ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).1 -
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).1) =
        fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1 ζ.2.1 ∧
      (1 / 2 : ℝ) • ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).2 -
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).2) =
        fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).2) z.2.1 ζ.2.1

-- L3b [lane S]: the isolated variation solves the isolated (internal-force) variational equation along the isolated motion.
def IsoVarOdeP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : Set (PairParam d), (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ,
  ∀ n k : ℕ, 0 < n → ∀ (hk : 2 ≤ k) (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k),
    z ∈ fiv5SIn hk l σ ρ pr K R δa → ∀ (ζ : Fiv5In d k) (t : ℝ),
      IntNoColl (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) ∧
      HasDerivAt (fun t' : ℝ =>
          fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t') z ζ)
        (fderiv ℝ (Perturb.intField 0 lam) (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t)
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ)) t

-- L3c [lane S]: A_iso lower bound (the observed block of the isolated readout in the directions u = (ζ.1, ζ.2.1)).
def IsoALowerP (d : ℕ) : Prop :=
  ∀ lam : ℝ, ∀ n k : ℕ, ∀ (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ,
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) (z : Fiv5In d k),
    0 < pr.1 → z.2.1 ≠ 0 → ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 → ∀ s : ℝ, |s| ≤ 1 →
    (∀ ξ : Pos d, ‖ξ‖ ≤ 2 * ‖fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') s 0).2) z.2.1 ξ‖) →
    ∀ ζ : Fiv5In d k, ζ.2.2 = 0 →
      ‖ζ‖ ≤ 4 * ‖(((((1 / 2 : ℝ) •
            ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
              (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 +
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
              (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)),
          ((1 / 2 : ℝ) •
            ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
              (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 +
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
              (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2))),
        (fun j : Fin (k - 2) =>
          fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
            (finProdFinEquiv (pat j, (⟨j.val + 1, by omega⟩ : Fin n)))),
        (1 / 2 : ℝ) •
          ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
            (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') s) z ζ
            (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2)) :
          (Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d)‖

-- L4 [F]: E1 in every chart direction (generalises the staged FailFiv5VarExport.chart_e1 from (0,0,ξ) to every ζ).
def ChartE1GenP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : Set (PairParam d), IsCompact K → (∀ κ ∈ K, IsPairParamDomain 0 κ) →
  ∀ R Cst : ℝ, 0 < Cst →
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ 2 * n → 0 < n → ∀ (k : ℕ) (hk : 2 ≤ k) (l : Fin n), k - 1 ≤ l.val →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (δa : ℝ) (z : Fiv5In d k),
    z ∈ fiv5SIn hk l σ ρ pr K R δa → ∀ x : ℝ → Config d (2 * n),
    IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x →
    (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
        ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
          Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) ∧
        ‖(x t j).2 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).2‖ ≤
          Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) →
    ∀ (ζ : Fiv5In d k) (v : ℝ → Config d (2 * n)), v 0 = fderiv ℝ (chartZ lam l σ ρ pr) z ζ →
    (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) →
    ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j : Fin (2 * n),
      ‖(v t j).1 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ j).1‖ ≤
        C * ((2 * n : ℕ) : ℝ) ^ (50 : ℝ) * t ^ 2 * ‖ζ‖ ∧
      ‖(v t j).2 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ j).2‖ ≤
        C * ((2 * n : ℕ) : ℝ) ^ (50 : ℝ) * |t| * ‖ζ‖

-- L5 [lane O]: differentiated one-pair relative comparison for pair 0 (pair_rel_var_bound; 5d-3 differentiated).
-- Inputs: the motion bound (constant Cst) and the L4 conclusion (constant C₁) as hypotheses; output h-gained bounds.
def ChartRelVarP (d : ℕ) : Prop :=
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : Set (PairParam d), IsCompact K → (∀ κ ∈ K, IsPairParamDomain 0 κ) →
  ∀ R Cst C₁ : ℝ, 0 < Cst → 0 ≤ C₁ →
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ 2 * n → ∀ hn : 0 < n, ∀ (k : ℕ) (hk : 2 ≤ k) (l : Fin n), k - 1 ≤ l.val →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (δa : ℝ) (z : Fiv5In d k),
    z ∈ fiv5SIn hk l σ ρ pr K R δa → ∀ x : ℝ → Config d (2 * n),
    IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x →
    (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j,
        ‖(x t j).1 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).1‖ ≤
          Cst * t ^ 2 * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) ∧
        ‖(x t j).2 - (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t j).2‖ ≤
          Cst * |t| * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) →
    ∀ (ζ : Fiv5In d k) (v : ℝ → Config d (2 * n)), v 0 = fderiv ℝ (chartZ lam l σ ρ pr) z ζ →
    (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) →
    (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)), ∀ j : Fin (2 * n),
      ‖(v t j).1 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ j).1‖ ≤
        C₁ * ((2 * n : ℕ) : ℝ) ^ (50 : ℝ) * t ^ 2 * ‖ζ‖ ∧
      ‖(v t j).2 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ j).2‖ ≤
        C₁ * ((2 * n : ℕ) : ℝ) ^ (50 : ℝ) * |t| * ‖ζ‖) →
    ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
      ‖((v t (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).1 -
            (v t (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).1) -
          ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
              (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).1 -
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
              (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).1)‖ ≤
        C * ((2 * n : ℕ) : ℝ) ^ (100 : ℝ) * stepH 1000 (2 * n) * t ^ 2 * ‖ζ‖ ∧
      ‖((v t (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).2 -
            (v t (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).2) -
          ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
              (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).2 -
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
              (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).2)‖ ≤
        C * ((2 * n : ℕ) : ℝ) ^ (100 : ℝ) * stepH 1000 (2 * n) * |t| * ‖ζ‖

-- L6 [F]: the assembly = F's node of CHARTPKG_SPLIT 766ba064 (defs there, unchanged).
def ChartLowerAsmP (d : ℕ) : Prop :=
  ChartPkgSplit.GlogP d → ChartPkgSplit.ChartTideP d → ChartPkgSplit.ChartLowerP d

end KineticRiesz.Impl.LaneG.FailEnt.ChartLowerSplit
