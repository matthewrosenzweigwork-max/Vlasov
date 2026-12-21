module

public import KineticRiesz.Impl.LaneG.FailFlowParamInst
public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth
public import KineticRiesz.Impl.LaneG.FailFiv5VarMotion
public import KineticRiesz.Impl.LaneG.FailFiv5VarExport
public import KineticRiesz.Impl.LaneS.B3Frame
public import KineticRiesz.Impl.LaneG.FailFiv5LowerSplit

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] L3b: the isolated variation solves the isolated variational equation (lane W)

`isoVarOde_holds : ChartLowerSplit.IsoVarOdeP d` for every `d`, against the def `IsoVarOdeP` of F's staged module `FailFiv5LowerSplit`
(byte-copied from `Workers/F/shared/CHART_LOWER_SPLIT.lean.txt`, sha 16527d73).

Route. For `z ∈ fiv5SIn` the isolated motion `g z' t = grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t`
consists of isolated group orbits, for every `z'` near `z` (the chart frame of `chartK` is orthonormal for every `w` off the
cut locus, `isPairParamDomain_chartK`). The staged local smooth flow `exists_localFlow_int` of the isolated-groups field
`intField` (cutoff `G = intField` on an open `V` around the orbit through `z`, flow `Y`) identifies `g z' t = Y t (g z' 0)`
on `(-T, T)` for `z'` near `z` (uniqueness `eqOn_Ioo_of_contDiffOn` inside `exists_localFlow_int`), and the staged
`hasDerivAt_param_flow` (variational equation of `Y t ∘ chartZ`) gives the derivative in `t` of `D_z g z' t ζ`.
`IntNoColl` is `intNoColl_grpConfig` for the isolated pair orbits.

Reuse (provenance): F's staged `FailFlowParamInst.exists_localFlow_int`, `intNoColl_grpConfig`, `FailFlowParam.hasDerivAt_param_flow`,
`FailFiv5VarSmooth.contDiffAt_chartZ`, `FailFiv5VarMotion.chartW`; lane S's staged `B3.frame_chartK`, `B3.add_ne_zero_of_cap`
(R329); I1-C2 `Psi_spec`. UNCONDITIONAL. No extra hypotheses. Author W.
-/

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

namespace KineticRiesz.Impl.LaneW

variable {d : ℕ}

/-- For every `w ≠ 0` off the cut locus, the chart parameter of `chartK` lies in the pair-parameter domain
(orthonormal frame by lane S's staged `B3.frame_chartK`). -/
theorem isPairParamDomain_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e c w : Pos d} {b u₀ : ℝ} (hb : 0 < b)
    (he : ‖e‖ = 1) (hc : ‖c‖ = 1) (hce : inner ℝ c e = 0) (hw : w ≠ 0) (hne : ‖w‖⁻¹ • w + e ≠ 0) :
    IsPairParamDomain 0 (chartK σ e b u₀ c w) :=
  ⟨norm_pos_iff.2 hw, fun h0 => absurd h0 (lt_irrefl 0), fun _ => hb,
    Impl.LaneS.B3.frame_chartK hσ he b u₀ hc hce hw hne⟩

/-- Chart facts on the restricted set. -/
theorem chart_facts (hd : 2 ≤ d) {n k : ℕ} {hk : 2 ≤ k} {l : Fin n} {σ : ℝ} {ρ : Fin n → Pos d × Pos d × PairParam d}
    {pr : ℝ × ℝ × Pos d} {K : Set (PairParam d)} (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) {R δa : ℝ}
    {z : Fiv5In d k} (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) :
    0 < pr.1 ∧ z.2.1 ≠ 0 ∧ ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 := by
  have hdom := hKdom _ hz.2.2.2.2.2.2.1
  have hcap := hz.2.2.2.2.2.1
  have he := norm_capRef hd σ
  have hw : z.2.1 ≠ 0 := by
    intro h0
    rw [h0] at hcap
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, he] at hcap
    norm_num at hcap
  exact ⟨hdom.2.2.1 rfl, hw, Impl.LaneS.B3.add_ne_zero_of_cap he hcap⟩

/-- **L3b** (IsoVarOdeP, CHART_LOWER_SPLIT 16527d73). -/
theorem isoVarOde_holds (d : ℕ) : ChartLowerSplit.IsoVarOdeP d := by
  unfold ChartLowerSplit.IsoVarOdeP
  intro hd lam hlam K hKdom R δa n k hn hk l σ hσ ρ pr z hz ζ t
  obtain ⟨hb, hw, hne⟩ := chart_facts hd hKdom hz
  have hN : 0 < 2 * n := by omega
  have he := norm_capRef hd σ
  have hdomZ : ∀ z' : Fiv5In d k, z'.2.1 ≠ 0 → ‖z'.2.1‖⁻¹ • z'.2.1 + capRef d σ ≠ 0 →
      IsPairParamDomain 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z'.2.1) := fun z' h1 h2 =>
    isPairParamDomain_chartK hσ hb he hz.2.2.2.1 hz.2.2.2.2.1 h1 h2
  have horb : ∀ z' : Fiv5In d k, z'.2.1 ≠ 0 → ‖z'.2.1‖⁻¹ • z'.2.1 + capRef d σ ≠ 0 →
      ∀ i : Fin n, IsGroupOrbit 0 (lam / ((2 * n : ℕ) : ℝ)) (chartW lam σ ρ pr z' i) := by
    intro z' h1 h2 i
    by_cases hi : i.val = 0
    · have hfun : chartW lam σ ρ pr z' i =
          I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z'.2.1) := by
        funext t'; simp only [chartW, hi, ↓reduceIte]
      rw [hfun]
      exact (I1C2.Psi_spec hlam hN (hdomZ z' h1 h2)).1.1
    · have hfun : chartW lam σ ρ pr z' i = I1C2.Psi lam (2 * n) (ρ i).2.2 := by
        funext t'; simp only [chartW, hi, ↓reduceIte]
      rw [hfun]
      exact (I1C2.Psi_spec hlam hN (hKdom _ (hz.2.2.1 i hi))).1.1
  have hnc : IntNoColl (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) :=
    intNoColl_grpConfig (fun i t' => (horb z hw hne i).1 t') t
  refine ⟨hnc, ?_⟩
  set T : ℝ := |t| + 1 with hTdef
  have hT : 0 < T := by positivity
  have htT : t ∈ Ioo (-T) T := by
    constructor <;> cases abs_cases t <;> linarith
  obtain ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, O, hO, hYO, hid⟩ :=
    exists_localFlow_int (m := 2) (n := n) (d := d) 0 lam hT (C₀ := chartC l ρ z) (P₀ := chartP ρ z)
      (w₀ := chartW lam σ ρ pr z) (horb z hw hne)
  -- the central configuration is `C²` in the chart
  have hZc : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
  have hZd : DifferentiableAt ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') 0) z := hZc.differentiableAt (by norm_num)
  have hZO : ∀ᶠ z' in 𝓝 z, grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') 0 ∈ O :=
    hZd.continuousAt.preimage_mem_nhds hO
  -- near `z` the chart is still off the cut locus
  have hcw : ContinuousAt (fun z' : Fiv5In d k => z'.2.1) z :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hev1 : ∀ᶠ z' in 𝓝 z, z'.2.1 ≠ 0 := hcw.eventually_ne hw
  have hev2 : ∀ᶠ z' in 𝓝 z, ‖z'.2.1‖⁻¹ • z'.2.1 + capRef d σ ≠ 0 := by
    have hc2 : ContinuousAt (fun z' : Fiv5In d k => ‖z'.2.1‖⁻¹ • z'.2.1 + capRef d σ) z :=
      ((hcw.norm.inv₀ (norm_ne_zero_iff.2 hw)).smul hcw).add continuousAt_const
    exact hc2.eventually_ne hne
  have hEq : ∀ t' ∈ Ioo (-T) T, (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t') =ᶠ[𝓝 z]
      fun z' => Y t' (grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') 0) := by
    intro t' ht'
    filter_upwards [hZO, hev1, hev2] with z' h0 h1 h2
    exact (hid _ _ _ (horb z' h1 h2) h0 t' ht').symm
  have hZzO : grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) 0 ∈ O := mem_of_mem_nhds hO
  have hYz : ∀ t' ∈ Ioo (-T) T, Y t' (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) 0) =
      grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t' :=
    fun t' ht' => hid _ _ _ (horb z hw hne) hZzO t' ht'
  have hP := hasDerivAt_param_flow hGs hYs hYj hv1 hZd ζ t
  have hIoo : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (-T) T := isOpen_Ioo.mem_nhds htT
  have hfun : (fun t' : ℝ => fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t') z ζ) =ᶠ[𝓝 t]
      fun t' => fderiv ℝ (fun z' : Fiv5In d k =>
        Y t' (grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') 0)) z ζ :=
    hIoo.mono fun t' ht' => by beta_reduce; rw [(hEq t' ht').fderiv_eq]
  have hD := hP.congr_of_eventuallyEq hfun
  have hYV : Y t (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) 0) ∈ V :=
    ((hYO _ hZzO t (Ioo_subset_Icc_self htT)).1)
  have hG : fderiv ℝ G (Y t (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) 0)) =
      fderiv ℝ (Perturb.intField 0 lam) (grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t) := by
    rw [fderiv_eq_of_eqOn hV hGF hYV, hYz t htT]
  have hEqt : fderiv ℝ (fun z' : Fiv5In d k =>
      Y t (grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') 0)) z ζ =
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ := by
    rw [(hEq t htT).fderiv_eq]
  rw [hG, hEqt] at hD
  exact hD

end KineticRiesz.Impl.LaneW
