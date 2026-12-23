module

public import KineticRiesz.Impl.LaneG.FailFiv5VarFlow

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] piece L2: the all-direction first variation (lane F)

CHART_LOWER_SPLIT v1 (16527d73) `ChartVarFlowGenP`. Generalises the staged `chart_var_flow` (direction `(0, 0, ξ)`) to every
chart direction `ζ`: near the collision-free `Z₀ = chartZ z` the exact motion is a smooth local flow `Y`, the variation is
`v t = DY_t(Z₀) (DchartZ(z) ζ)`, it solves the first variational equation, and `fiv5Out` is the fixed linear readout
`fiv5ReadCLM` of `Y_{σh} ∘ chartZ` near `z`, so `D fiv5Out z ζ = fiv5ReadCLM (v (σh))`. Source l.6596-6612, 6646-6650.
UNCONDITIONAL. Author F; reviewer R.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The output readout of `fiv5Out` as a continuous linear map on configurations: centre phase of pair `0`, the observed
singles, the velocity and position half differences of pair `0`. -/
def fiv5ReadCLM {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (pat : Fin (k - 2) → Fin 2) :
    Config d (2 * n) →L[ℝ] Fiv5Out d k :=
  (((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))) +
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))))).prod
    ((1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))) +
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n))))))).prod
  ((ContinuousLinearMap.pi fun j : Fin (k - 2) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => Pos d × Pos d)
        (finProdFinEquiv (pat j, (⟨j.val + 1, by omega⟩ : Fin n)))).prod
    ((pairVelCLM (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))
        (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).prod
      (pairPosCLM (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))
        (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n))))))

theorem fiv5ReadCLM_apply {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (pat : Fin (k - 2) → Fin 2) (V : Config d (2 * n)) :
    fiv5ReadCLM hkn hk pat V =
      ((((1 / 2 : ℝ) • ((V (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 +
            (V (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)),
          ((1 / 2 : ℝ) • ((V (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 +
            (V (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2))),
        (fun j : Fin (k - 2) => V (finProdFinEquiv (pat j, (⟨j.val + 1, by omega⟩ : Fin n)))),
        (1 / 2 : ℝ) • ((V (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
            (V (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2),
        (1 / 2 : ℝ) • ((V (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
            (V (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)) := by
  simp only [fiv5ReadCLM, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', pairVelCLM_apply, pairPosCLM_apply]
  rfl

theorem fiv5Out_eq_read (lam H : ℝ) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) (z : Fiv5In d k) :
    fiv5Out lam H hkn hk l σ ρ pr pat z = fiv5ReadCLM hkn hk pat (chartEnd lam H l σ ρ pr z) := by
  rw [fiv5ReadCLM_apply]
  rfl

/-- **L2 (CHART_LOWER_SPLIT `ChartVarFlowGenP`).** -/
theorem chart_var_flow_gen (d : ℕ) :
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
              (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)) : Fiv5Out d k) := by
  intro lam hlam n k hkn hk l σ hσ ρ pr pat z hb hw hne x hx
  have hN : 0 < 2 * n := by omega
  set h := stepH 1000 (2 * n) with hhdef
  have hh : 0 < h := Perturb.stepH_pos hN
  set Z₀ := chartZ lam l σ ρ pr z with hZ₀def
  have h0I : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hZ0 : NoCollision Z₀ := by
    have := hx.2.1 0 h0I; rwa [hx.1] at this
  obtain ⟨G, V, hV, -, hGF, hG, Y, -, hYs, hYj, hv1, -, O, hO, hOprop⟩ :=
    exists_localFlow_ode (d := d) (N := 2 * n) (s := 0) le_rfl hlam hh hZ0
  have hZO : Z₀ ∈ O := mem_of_mem_nhds hO
  have hσI : σ * h ∈ Icc (-h) h := by
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hdZ : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
  have hdiff : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z := hdZ.differentiableAt (by norm_num)
  have hev : ∀ᶠ z' in 𝓝 z, chartZ lam l σ ρ pr z' ∈ O := hdiff.continuousAt.preimage_mem_nhds hO
  have hYd : DifferentiableAt ℝ (Y (σ * h)) Z₀ := ((hYs (σ * h)).differentiable (by simp)) Z₀
  have hEnd : ∀ᶠ z' in 𝓝 z, chartEnd lam 1000 l σ ρ pr z' = Y (σ * h) (chartZ lam l σ ρ pr z') :=
    hev.mono fun z' hz' => (hOprop _ hz').2 h hh.le le_rfl (σ * h) hσI
  have hEq : fiv5Out lam 1000 hkn hk l σ ρ pr pat =ᶠ[𝓝 z]
      fun z' => fiv5ReadCLM hkn hk pat (Y (σ * h) (chartZ lam l σ ρ pr z')) :=
    hEnd.mono fun z' hz' => by
      dsimp only; rw [fiv5Out_eq_read, hz']
  refine ⟨?_, fun ζ => ?_⟩
  · have hc : DifferentiableAt ℝ (fun z' => fiv5ReadCLM hkn hk pat (Y (σ * h) (chartZ lam l σ ρ pr z'))) z :=
      (fiv5ReadCLM hkn hk pat).differentiableAt.comp z (hYd.comp z hdiff)
    exact hc.congr_of_eventuallyEq hEq
  refine ⟨fun t => fderiv ℝ (Y t) Z₀ (fderiv ℝ (chartZ lam l σ ρ pr) z ζ), ?_, fun t ht => ?_, ?_⟩
  · show fderiv ℝ (Y 0) Z₀ (fderiv ℝ (chartZ lam l σ ρ pr) z ζ) = fderiv ℝ (chartZ lam l σ ρ pr) z ζ
    rw [hv1 0 Z₀, intervalIntegral.integral_same, add_zero]; rfl
  · have hYx : Y t Z₀ = x t := by
      rw [← (hOprop Z₀ hZO).2 h hh.le le_rfl t ht]
      exact exactFlowAt_eq_of_icc le_rfl hh.le hx ht
    have hmem : Y t Z₀ ∈ V := ((hOprop Z₀ hZO).1 t ht).1
    have hD := (hasDerivAt_fderiv_flow hG hYs hYj hv1 Z₀ t).clm_apply
      (hasDerivAt_const t (fderiv ℝ (chartZ lam l σ ρ pr) z ζ))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at hD
    rw [fderiv_eq_of_eqOn hV hGF hmem, hYx] at hD
    exact hD.hasDerivWithinAt
  · rw [fderiv_apply_of_eventuallyEq (fiv5ReadCLM hkn hk pat) hEq hYd hdiff, fiv5ReadCLM_apply]

end KineticRiesz.Impl.LaneG.FailEnt
