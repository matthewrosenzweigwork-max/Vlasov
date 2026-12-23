module

public import KineticRiesz.Impl.LaneVA.FlowCDVar2
public import KineticRiesz.Impl.LaneG.FailFiv5VarFlow
public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import KineticRiesz.Impl.LaneG.FailFlowE2Inst

/-!
# [FLOW-CD] node V5a: the exact chart variations solve the variational ODEs (lane VA)

`V5aP` of FLOWCD_D_SPLIT v1 (083e1ae0), proved for every `d` (`v5a_holds`), type byte-identical to the split.
Near the collision-free `Z₀ = chartZ z` the exact motion is the smooth local flow `Y` of `exists_localFlow_ode`;
`chartPhi t = Y t ∘ chartZ` near `z` for `t ∈ [-h,h]`, and `chartZ` is `C²` at `z` (`contDiffAt_chartZ`). The first and
second parameter variations then solve the variational equations (`hasDerivAt_param_flow`, `hasDerivAt_param2_flow`),
with `D²(odeField 0 lam)(x t)[v, v] = src2 lam (x t) v` (`fderiv2_odeField_apply`).
Reuse (provenance): staged `exists_localFlow_ode`, `exactFlowAt_eq_of_icc`, `hasDerivAt_param_flow`,
`hasDerivAt_param2_flow`, `fderiv_eq_of_eqOn`, `contDiffAt_chartZ`; own `FlowCDVar2`. UNCONDITIONAL.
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

/-- Exact chart motion at time `t` (real definition; `chartEnd = chartPhi (σh)` by `rfl`). -/
def chartPhi (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (t : ℝ) (z : Fiv5In d k) : Config d (2 * n) :=
  exactFlowAt (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) t (chartZ lam l σ ρ pr z)

example (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) :
    chartEnd lam 1000 l σ ρ pr = chartPhi (k := k) lam l σ ρ pr (σ * stepH 1000 (2 * n)) := rfl

/-- **[V5a]** exact first/second chart variations solve the variational equations (with `src2`). -/
theorem v5a_holds (d : ℕ) :
  ∀ {lam : ℝ}, 0 < lam → ∀ {n k : ℕ} (l : Fin n) {σ : ℝ}, (σ = 1 ∨ σ = -1) →
  ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k},
    0 < pr.1 → z.2.1 ≠ 0 → ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 → ∀ x : ℝ → Config d (2 * n),
    IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x →
    ∀ ν : Fiv5In d k,
      fderiv ℝ (chartPhi lam l σ ρ pr 0) z ν = fderiv ℝ (chartZ lam l σ ρ pr) z ν ∧
      fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr 0) z' ν) z ν =
        fderiv ℝ (fun z' => fderiv ℝ (chartZ lam l σ ρ pr) z' ν) z ν ∧
      ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        ContDiffAt ℝ 2 (chartPhi lam l σ ρ pr t) z ∧
        HasDerivWithinAt (fun s => fderiv ℝ (chartPhi lam l σ ρ pr s) z ν)
          (fderiv ℝ (odeField 0 lam) (x t) (fderiv ℝ (chartPhi lam l σ ρ pr t) z ν))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t ∧
        HasDerivWithinAt (fun s => fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr s) z' ν) z ν)
          (fderiv ℝ (odeField 0 lam) (x t) (fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr t) z' ν) z ν) +
            src2 lam (x t) (fderiv ℝ (chartPhi lam l σ ρ pr t) z ν))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t := by
  intro lam hlam n k l σ hσ ρ pr z hb hw hne x hx ν
  have hN : 0 < 2 * n := by have := l.pos; omega
  set h := stepH 1000 (2 * n) with hhdef
  have hh : 0 < h := Perturb.stepH_pos hN
  have h0I : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  set Z₀ := chartZ lam l σ ρ pr z with hZ₀def
  have hZ0 : NoCollision Z₀ := by
    have := hx.2.1 0 h0I; rwa [hx.1] at this
  obtain ⟨G, V, hV, -, hGF, hG, Y, hYeq, hYs, hYj, hv1, hv2, O, hO, hOprop⟩ :=
    exists_localFlow_ode (d := d) (N := 2 * n) (s := 0) le_rfl hlam hh hZ0
  have hZO : Z₀ ∈ O := mem_of_mem_nhds hO
  have hZ : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
  have hdiff : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z := hZ.differentiableAt (by norm_num)
  have hev : ∀ᶠ z' in 𝓝 z, chartZ lam l σ ρ pr z' ∈ O := hdiff.continuousAt.preimage_mem_nhds hO
  -- near `z`, `chartPhi s = Y s ∘ chartZ` for `s ∈ [-h,h]`
  have hEnd : ∀ᶠ z' in 𝓝 z, ∀ s ∈ Icc (-h) h, chartPhi lam l σ ρ pr s z' = Y s (chartZ lam l σ ρ pr z') :=
    hev.mono fun z' hz' s hs => (hOprop _ hz').2 h hh.le le_rfl s hs
  -- the identification of derivatives at a fixed time
  have hEq : ∀ s ∈ Icc (-h) h, chartPhi lam l σ ρ pr s =ᶠ[𝓝 z] fun z' => Y s (chartZ lam l σ ρ pr z') :=
    fun s hs => hEnd.mono fun z' hz' => hz' s hs
  have hD1 : ∀ s ∈ Icc (-h) h, fderiv ℝ (chartPhi lam l σ ρ pr s) z ν =
      fderiv ℝ (fun z' => Y s (chartZ lam l σ ρ pr z')) z ν := fun s hs => by
    rw [(hEq s hs).fderiv_eq]
  have hD2 : ∀ s ∈ Icc (-h) h, fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr s) z' ν) z ν =
      fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Y s (chartZ lam l σ ρ pr z'')) z' ν) z ν := fun s hs => by
    have h1 : (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr s) z' ν) =ᶠ[𝓝 z]
        fun z' => fderiv ℝ (fun z'' => Y s (chartZ lam l σ ρ pr z'')) z' ν :=
      (hEq s hs).eventuallyEq_nhds.mono fun z' hz' => by dsimp only; rw [hz'.fderiv_eq]
    rw [h1.fderiv_eq]
  -- `Y t Z₀ = x t` and the field `G` is `odeField` near it
  have hYx : ∀ t ∈ Icc (-h) h, Y t Z₀ = x t := fun t ht => by
    rw [← (hOprop Z₀ hZO).2 h hh.le le_rfl t ht]
    exact exactFlowAt_eq_of_icc le_rfl hh.le hx ht
  have hmemV : ∀ t ∈ Icc (-h) h, x t ∈ V := fun t ht => by
    rw [← hYx t ht]; exact ((hOprop Z₀ hZO).1 t ht).1
  have hncx : ∀ t ∈ Icc (-h) h, NoCollision (x t) := fun t ht => hx.2.1 t ht
  have hY0 : ∀ z', Y 0 z' = z' := fun z' => by
    rw [hYeq 0 z', intervalIntegral.integral_same, add_zero]
  have hEq0 : chartPhi lam l σ ρ pr 0 =ᶠ[𝓝 z] chartZ lam l σ ρ pr :=
    (hEq 0 h0I).mono fun z' hz' => by dsimp only at hz' ⊢; rw [hz', hY0]
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [hEq0.fderiv_eq]
  · have h1 : (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr 0) z' ν) =ᶠ[𝓝 z]
        fun z' => fderiv ℝ (chartZ lam l σ ρ pr) z' ν :=
      hEq0.eventuallyEq_nhds.mono fun z' hz' => by dsimp only; rw [hz'.fderiv_eq]
    rw [h1.fderiv_eq]
  · exact (((hYs t).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp z hZ).congr_of_eventuallyEq (hEq t ht)
  · have hp := (hasDerivAt_param_flow hG hYs hYj hv1 hdiff ν t).hasDerivWithinAt (s := Icc (-h) h)
    have hgx : fderiv ℝ G (Y t Z₀) = fderiv ℝ (odeField 0 lam) (x t) := by
      rw [hYx t ht]; exact fderiv_eq_of_eqOn hV hGF (hmemV t ht)
    have key : fderiv ℝ G (Y t Z₀) (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν) =
        fderiv ℝ (odeField 0 lam) (x t) (fderiv ℝ (chartPhi lam l σ ρ pr t) z ν) := by
      rw [hgx, hD1 t ht]
    exact (hp.congr_deriv key).congr (fun s hs => hD1 s hs) (hD1 t ht)
  · have hp := (hasDerivAt_param2_flow hG hYs hYj hv1 hv2 hZ ν ν t).hasDerivWithinAt (s := Icc (-h) h)
    have hgx : fderiv ℝ G (Y t Z₀) = fderiv ℝ (odeField 0 lam) (x t) := by
      rw [hYx t ht]; exact fderiv_eq_of_eqOn hV hGF (hmemV t ht)
    have hGx : G =ᶠ[𝓝 (x t)] odeField 0 lam := Filter.eventuallyEq_of_mem (hV.mem_nhds (hmemV t ht)) hGF
    have hgx2 : fderiv ℝ (fderiv ℝ G) (Y t Z₀) = fderiv ℝ (fderiv ℝ (odeField 0 lam)) (x t) := by
      rw [hYx t ht]; exact hGx.fderiv.fderiv_eq
    have key : fderiv ℝ G (Y t Z₀)
          (fderiv ℝ (fun q' => fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) q' ν) z ν) +
        fderiv ℝ (fderiv ℝ G) (Y t Z₀) (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν)
          (fderiv ℝ (fun q => Y t (chartZ lam l σ ρ pr q)) z ν) =
        fderiv ℝ (odeField 0 lam) (x t) (fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr t) z' ν) z ν) +
          src2 lam (x t) (fderiv ℝ (chartPhi lam l σ ρ pr t) z ν) := by
      rw [hgx, hgx2, ← hD2 t ht, ← hD1 t ht,
        KineticRiesz.Impl.LaneVA.fderiv2_odeField_apply (m := 2) (n := n) lam (hncx t ht)]
    exact (hp.congr_deriv key).congr (fun s hs => hD2 s hs) (hD2 t ht)

end KineticRiesz.Impl.LaneV.FlowCDSplit
