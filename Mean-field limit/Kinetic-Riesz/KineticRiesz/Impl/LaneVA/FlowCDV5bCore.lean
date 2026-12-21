module

public import KineticRiesz.Impl.LaneVA.FlowCDIsoDom
public import KineticRiesz.Impl.LaneVA.FlowCDVar2
public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth
public import KineticRiesz.Impl.LaneG.FailFiv5VarMotion
public import KineticRiesz.Impl.LaneG.FailFlowParamInst
public import KineticRiesz.Impl.LaneG.FailFlowE2Inst

/-!
# [FLOW-CD] node V5b (core): the isolated chart variations solve the isolated variational ODEs (lane VA)

`chartG` is the isolated chart motion of FLOWCD_D_SPLIT v1 (083e1ae0), copied verbatim. At a chart point `z` with
`b > 0`, `w ≠ 0`, `n_σ + e ≠ 0`, the pair-0 parameter in the domain and the other pairs' parameters in the domain
(these are the `fiv5SE` clauses used), the isolated motions are the local smooth flow `Y` of `intField` (`exists_localFlow_int`)
composed with `chartZ` for all `q` near `z` and `s` in a window around `t`; the domain lemma `chartK_domain_near` supplies the
orbit property of the pair-0 phase near `z`. The first and second parameter variations then solve the variational equations
(`hasDerivAt_param_flow`, `hasDerivAt_param2_flow`), with `D²(intField 0 lam)[v, v] = src2Int lam · v`
(`fderiv2_intField_apply`). Both clauses are on all of `ℝ` in `t`. Reuse (provenance): staged `exists_localFlow_int`,
`intNoColl_grpConfig`, `hasDerivAt_param_flow`, `hasDerivAt_param2_flow`, `fderiv_eq_of_eqOn`, `contDiffAt_chartZ`,
`chartZ_eq_grpConfig`, `I1C2.Psi_spec`; own `FlowCDVar2`, `FlowCDIsoDom`. UNCONDITIONAL.
Author VA (Sonnet 5.5); reviewer R.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCDSplit

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneV
open KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- Isolated chart motion (real definition; goes into V5b's file). -/
def chartG (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) (t : ℝ) : Config d (2 * n) :=
  grpConfig (chartC l ρ z) (chartP ρ z) (chartW lam σ ρ pr z) t


/-- **[V5b] core.** The isolated first/second chart variations solve the isolated variational equations, at every chart
point with the domain data (no `fiv5SE` needed). -/
theorem chart_iso_var_core {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k}
    (hb : 0 < pr.1) (hw : z.2.1 ≠ 0) (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0)
    (hK0 : IsPairParamDomain 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1))
    (hKρ : ∀ j : Fin n, j.val ≠ 0 → IsPairParamDomain 0 (ρ j).2.2) (ν : Fiv5In d k) (t : ℝ) :
    IntNoColl (chartG lam l σ ρ pr z t) ∧
      HasDerivAt (fun s => fderiv ℝ (fun z' => chartG lam l σ ρ pr z' s) z ν)
        (fderiv ℝ (intField 0 lam) (chartG lam l σ ρ pr z t) (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν)) t ∧
      HasDerivAt (fun s => fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' s) z' ν) z ν)
        (fderiv ℝ (intField 0 lam) (chartG lam l σ ρ pr z t)
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν) +
          src2Int lam (chartG lam l σ ρ pr z t) (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν)) t := by
  have hn : 0 < n := l.pos
  have hN : 0 < 2 * n := by omega
  -- every pair orbit of the chart is a group orbit as soon as the pair-0 parameter is in the domain
  have horb : ∀ q : Fiv5In d k,
      IsPairParamDomain 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 q.2.1) →
      ∀ i : Fin n, IsGroupOrbit 0 (lam / ((2 * n : ℕ) : ℝ)) (chartW lam σ ρ pr q i) := by
    intro q hq i
    by_cases hi : i.val = 0
    · have he : chartW lam σ ρ pr q i =
          I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 q.2.1) := by
        funext t'; exact if_pos hi
      rw [he]; exact (I1C2.Psi_spec hlam hN hq).1.1
    · have he : chartW lam σ ρ pr q i = I1C2.Psi lam (2 * n) (ρ i).2.2 := by
        funext t'; exact if_neg hi
      rw [he]; exact (I1C2.Psi_spec hlam hN (hKρ i hi)).1.1
  -- the pair-0 parameter stays in the domain near `z`
  have hdomEv : ∀ᶠ q in 𝓝 z, IsPairParamDomain 0 (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 q.2.1) := by
    have h1' : ContinuousAt (fun q : Fiv5In d k => q.2.1) z := by fun_prop
    have h1 : ∀ᶠ q in 𝓝 z, q.2.1 ≠ 0 := h1'.eventually_ne hw
    have h2c : ContinuousAt (fun q : Fiv5In d k => ‖q.2.1‖⁻¹ • q.2.1 + capRef d σ) z :=
      ((h1'.norm.inv₀ (norm_ne_zero_iff.2 hw)).smul h1').add continuousAt_const
    have h2 : ∀ᶠ q in 𝓝 z, ‖q.2.1‖⁻¹ • q.2.1 + capRef d σ ≠ 0 := h2c.eventually_ne hne
    filter_upwards [h1, h2] with q hq1 hq2
    exact KineticRiesz.Impl.LaneVA.chartK_domain_near hb hw hne hK0 hq1 hq2
  have hZeq : ∀ q : Fiv5In d k, chartZ lam l σ ρ pr q =
      grpConfig (chartC l ρ q) (chartP ρ q) (chartW lam σ ρ pr q) 0 := fun q => chartZ_eq_grpConfig lam l σ ρ pr q
  have hZ : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
  have hdiff : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z := hZ.differentiableAt (by norm_num)
  -- the local flow of the isolated field on a window around `t`
  set T : ℝ := |t| + 1 with hTdef
  have hT : 0 < T := by positivity
  have htT : t ∈ Ioo (-T) T := by
    have := abs_lt.1 (show |t| < T by rw [hTdef]; linarith)
    exact ⟨this.1, this.2⟩
  obtain ⟨G, V, hV, -, hGF, hGs, Y, -, hYs, hYj, hv1, hv2, O, hO, hOprop, hid⟩ :=
    exists_localFlow_int (d := d) (m := 2) (n := n) 0 lam hT (C₀ := chartC l ρ z) (P₀ := chartP ρ z)
      (w₀ := chartW lam σ ρ pr z) (horb z hK0)
  have hO' : O ∈ 𝓝 (chartZ lam l σ ρ pr z) := by rw [hZeq]; exact hO
  have hZO : ∀ᶠ q in 𝓝 z, chartZ lam l σ ρ pr q ∈ O := hdiff.continuousAt.preimage_mem_nhds hO'
  have hNb : ∀ᶠ q in 𝓝 z, ∀ s ∈ Ioo (-T) T, chartG lam l σ ρ pr q s = Y s (chartZ lam l σ ρ pr q) := by
    filter_upwards [hdomEv, hZO] with q hq hqO s hs
    have h := hid (chartC l ρ q) (chartP ρ q) (chartW lam σ ρ pr q) (horb q hq)
      (by rw [← hZeq]; exact hqO) s hs
    rw [← hZeq] at h
    exact h.symm
  have hZ0O : chartZ lam l σ ρ pr z ∈ O := mem_of_mem_nhds hO'
  have htI : t ∈ Icc (-T) T := Ioo_subset_Icc_self htT
  have hYV : Y t (chartZ lam l σ ρ pr z) ∈ V := (hOprop _ hZ0O t htI).1
  have hYz : chartG lam l σ ρ pr z t = Y t (chartZ lam l σ ρ pr z) := hNb.self_of_nhds t htT
  have hncz : IntNoColl (chartG lam l σ ρ pr z t) :=
    intNoColl_grpConfig (fun i s => (horb z hK0 i).1 s) t
  have hgx : fderiv ℝ G (chartG lam l σ ρ pr z t) = fderiv ℝ (intField (m := 2) (n := n) 0 lam) (chartG lam l σ ρ pr z t) := by
    rw [hYz]; exact fderiv_eq_of_eqOn hV hGF hYV
  have hGx : G =ᶠ[𝓝 (Y t (chartZ lam l σ ρ pr z))] intField (m := 2) (n := n) 0 lam :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hYV) hGF
  have hgx2 : fderiv ℝ (fderiv ℝ G) (chartG lam l σ ρ pr z t) =
      fderiv ℝ (fderiv ℝ (intField (m := 2) (n := n) 0 lam)) (chartG lam l σ ρ pr z t) := by
    rw [hYz]; exact hGx.fderiv.fderiv_eq
  -- derivatives of the isolated motion agree with those of `Y ∘ chartZ` on the window
  have hF1 : ∀ s ∈ Ioo (-T) T, fderiv ℝ (fun z' => chartG lam l σ ρ pr z' s) z ν =
      fderiv ℝ (fun q => Y s (chartZ lam l σ ρ pr q)) z ν := fun s hs => by
    have h : (fun z' => chartG lam l σ ρ pr z' s) =ᶠ[𝓝 z] fun q => Y s (chartZ lam l σ ρ pr q) :=
      hNb.mono fun q hq => hq s hs
    rw [h.fderiv_eq]
  have hF2 : ∀ s ∈ Ioo (-T) T, fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' s) z' ν) z ν =
      fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Y s (chartZ lam l σ ρ pr z'')) z' ν) z ν := fun s hs => by
    have h1 : (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' s) z' ν) =ᶠ[𝓝 z]
        fun z' => fderiv ℝ (fun z'' => Y s (chartZ lam l σ ρ pr z'')) z' ν :=
      hNb.eventually_nhds.mono fun q hq => by
        have h : (fun z'' => chartG lam l σ ρ pr z'' s) =ᶠ[𝓝 q] fun z'' => Y s (chartZ lam l σ ρ pr z'') :=
          hq.mono fun q' hq' => hq' s hs
        dsimp only
        rw [h.fderiv_eq]
    rw [h1.fderiv_eq]
  refine ⟨hncz, ?_, ?_⟩
  · have hp := hasDerivAt_param_flow hGs hYs hYj hv1 hdiff ν t
    have key : fderiv ℝ G (Y t (chartZ lam l σ ρ pr z)) (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν) =
        fderiv ℝ (intField (m := 2) (n := n) 0 lam) (chartG lam l σ ρ pr z t)
          (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν) := by
      rw [← hYz, hgx, hF1 t htT]
    refine (hp.congr_deriv key).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htT] with s hs using hF1 s hs
  · have hp := hasDerivAt_param2_flow hGs hYs hYj hv1 hv2 hZ ν ν t
    have key : fderiv ℝ G (Y t (chartZ lam l σ ρ pr z))
          (fderiv ℝ (fun q' => fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) q' ν) z ν) +
        fderiv ℝ (fderiv ℝ G) (Y t (chartZ lam l σ ρ pr z))
          (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν)
          (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν) =
        fderiv ℝ (intField (m := 2) (n := n) 0 lam) (chartG lam l σ ρ pr z t)
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν) +
          src2Int lam (chartG lam l σ ρ pr z t) (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν) := by
      rw [← hYz, hgx, hgx2, hF1 t htT, hF2 t htT,
        KineticRiesz.Impl.LaneVA.fderiv2_intField_apply (m := 2) (n := n) lam hncz]
    refine (hp.congr_deriv key).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htT] with s hs using hF2 s hs

end KineticRiesz.Impl.LaneV.FlowCDSplit
