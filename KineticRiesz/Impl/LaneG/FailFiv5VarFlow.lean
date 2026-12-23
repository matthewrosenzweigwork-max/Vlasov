module

public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth
public import KineticRiesz.Impl.LaneG.FailFlowLocal
public import KineticRiesz.Impl.LaneG.FailFlowParam

/-!
# th:failure (iv), Fiv5 5d, [CHART-VAR] part (4): the `C_l`-variation and the chart derivatives (lane F)

Near the collision-free `Z₀ = chartZ z` the exact motion is a smooth local flow `Y` (`exists_localFlow_ode`).
The `C_l`-variation is `v t = DY_t(Z₀) ζ₀`, where `ζ₀` is the translation of pair `l` by `ξ`. Since `chartZ` is affine
in `C_l` (`chartZ_line`), `ζ₀ = DchartZ(z)(0,0,ξ)`. `v` solves the first variational equation
(`hasDerivAt_fderiv_flow`, with `DG = D odeField` on the open set `V`), and the two `fiv5Out` components used by
[5e-TIDE] are fixed linear maps of `Y_{σh} ∘ chartZ` near `z`, so their derivatives are those maps applied to `v(σh)`.
Source l.6596-6612.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The translation of pair `l` by `ξ` (positions only). -/
def zetaL {n : ℕ} (l : Fin n) (ξ : Pos d) : Config d (2 * n) :=
  fun j : Fin (2 * n) => if (finProdFinEquiv.symm j).2 = l then ((ξ, 0) : Pos d × Pos d) else 0

/-- The chart direction `(0, 0, ξ)` (move `C_l` only). -/
def dirL (k : ℕ) (ξ : Pos d) : Fiv5In d k := ((0 : Fin (k - 1) → Pos d × Pos d), (0 : Pos d), ξ)

theorem chartC_line {n k : ℕ} (l : Fin n) (hl : k - 1 ≤ l.val) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (z : Fiv5In d k) (ξ : Pos d) (s : ℝ) (i : Fin n) :
    chartC l ρ (z + s • dirL k ξ) i = chartC l ρ z i + (if i = l then s • ξ else 0) := by
  by_cases h : i.val < k - 1
  · have hil : i ≠ l := fun e => by rw [e] at h; omega
    simp [chartC, dirL, h, hil]
  · by_cases hil : i = l
    · subst hil; simp [chartC, dirL, h]
    · simp [chartC, h, hil]

theorem chartP_line {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d) (z : Fiv5In d k) (ξ : Pos d) (s : ℝ)
    (i : Fin n) : chartP ρ (z + s • dirL k ξ) i = chartP ρ z i := by
  by_cases h : i.val < k - 1
  · simp [chartP, dirL, h]
  · simp [chartP, h]

theorem chartX_line (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d)
    (z : Fiv5In d k) (ξ : Pos d) (s : ℝ) (i : Fin n) :
    chartX lam σ ρ pr (z + s • dirL k ξ) i = chartX lam σ ρ pr z i := by
  simp [chartX, dirL]

/-- `chartZ` is affine in `C_l`. -/
theorem chartZ_line (lam : ℝ) {n k : ℕ} (l : Fin n) (hl : k - 1 ≤ l.val) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) (ξ : Pos d) (s : ℝ) :
    chartZ lam l σ ρ pr (z + s • dirL k ξ) = chartZ lam l σ ρ pr z + s • zetaL l ξ := by
  funext j
  simp only [chartZ, grpConfig, chartC_line l hl, chartP_line, chartX_line, Pi.add_apply, Pi.smul_apply, zetaL]
  by_cases h : (finProdFinEquiv.symm j).2 = l
  · simp only [h, ↓reduceIte]
    ext
    · simp; abel
    · simp
  · have h' : ¬ j.modNat = l := by simpa using h
    simp [h']

theorem fderiv_chartZ_dirL (lam : ℝ) {n k : ℕ} (l : Fin n) (hl : k - 1 ≤ l.val) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k}
    (hz : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z) (ξ : Pos d) :
    fderiv ℝ (chartZ lam l σ ρ pr) z (dirL k ξ) = zetaL l ξ := by
  have h1 : HasDerivAt (fun s : ℝ => chartZ lam l σ ρ pr (z + s • dirL k ξ))
      (fderiv ℝ (chartZ lam l σ ρ pr) z (dirL k ξ)) 0 := by
    have hl' : HasDerivAt (fun s : ℝ => z + s • dirL k ξ) (dirL k ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirL k ξ)).const_add z
    have hz' : HasFDerivAt (chartZ lam l σ ρ pr) (fderiv ℝ (chartZ lam l σ ρ pr) z) (z + (0 : ℝ) • dirL k ξ) := by
      simpa using hz.hasFDerivAt
    exact hz'.comp_hasDerivAt (0 : ℝ) hl'
  have h2 : HasDerivAt (fun s : ℝ => chartZ lam l σ ρ pr (z + s • dirL k ξ)) (zetaL l ξ) 0 := by
    simp only [chartZ_line lam l hl σ ρ pr z ξ]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (zetaL l ξ)).const_add (chartZ lam l σ ρ pr z)
  exact h1.unique h2

/-- Generic chain rule through an eventual identity `f = L ∘ Φ ∘ ψ`. -/
theorem fderiv_apply_of_eventuallyEq {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} (L : G →L[ℝ] H) {Φ : F → G} {ψ : E → F} {z : E}
    (hev : f =ᶠ[𝓝 z] fun z' => L (Φ (ψ z'))) (hΦ : DifferentiableAt ℝ Φ (ψ z))
    (hψ : DifferentiableAt ℝ ψ z) (ν : E) :
    fderiv ℝ f z ν = L (fderiv ℝ Φ (ψ z) (fderiv ℝ ψ z ν)) := by
  have hc : HasFDerivAt (fun z' => L (Φ (ψ z'))) (L.comp ((fderiv ℝ Φ (ψ z)).comp (fderiv ℝ ψ z))) z :=
    L.hasFDerivAt.comp z (hΦ.hasFDerivAt.comp z hψ.hasFDerivAt)
  rw [hev.fderiv_eq, hc.fderiv]
  rfl

/-- Velocity half difference of a fixed pair, as a continuous linear map. -/
def pairVelCLM {N : ℕ} (j0 j1 : Fin N) : Config d N →L[ℝ] Pos d :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.proj j0) -
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.proj j1))

/-- Position half difference of a fixed pair, as a continuous linear map. -/
def pairPosCLM {N : ℕ} (j0 j1 : Fin N) : Config d N →L[ℝ] Pos d :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.proj j0) -
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.proj j1))

theorem pairVelCLM_apply {N : ℕ} (j0 j1 : Fin N) (X : Config d N) :
    pairVelCLM j0 j1 X = (1 / 2 : ℝ) • ((X j0).2 - (X j1).2) := by
  simp [pairVelCLM]

theorem pairPosCLM_apply {N : ℕ} (j0 j1 : Fin N) (X : Config d N) :
    pairPosCLM j0 j1 X = (1 / 2 : ℝ) • ((X j0).1 - (X j1).1) := by
  simp [pairPosCLM]

/-- **[CHART-VAR] (4), flow part.** The `C_l`-variation along the exact motion, and the chart derivatives of `Y'(σh)`,
`Y(σh)` in the direction `(0, 0, ξ)`. -/
theorem chart_var_flow {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n)
    (hl : k - 1 ≤ l.val) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) {x : ℝ → Config d (2 * n)}
    (hx : IsCFSolutionIcc (odeField 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)) (chartZ lam l σ ρ pr z) x)
    (ξ : Pos d) :
    ∃ v : ℝ → Config d (2 * n), v 0 = zetaL l ξ ∧
      (∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
        HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t))
          (Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))) t) ∧
      fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) z (dirL k ξ) =
        (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
          (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2) ∧
      fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) z (dirL k ξ) =
        (1 / 2 : ℝ) • ((v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
          (v (σ * stepH 1000 (2 * n)) (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1) := by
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
  set ζ := zetaL (d := d) l ξ with hζ
  refine ⟨fun t => fderiv ℝ (Y t) Z₀ ζ, ?_, fun t ht => ?_, ?_⟩
  · show fderiv ℝ (Y 0) Z₀ ζ = ζ
    rw [hv1 0 Z₀, intervalIntegral.integral_same, add_zero]; rfl
  · have hYx : Y t Z₀ = x t := by
      rw [← (hOprop Z₀ hZO).2 h hh.le le_rfl t ht]
      exact exactFlowAt_eq_of_icc le_rfl hh.le hx ht
    have hmem : Y t Z₀ ∈ V := ((hOprop Z₀ hZO).1 t ht).1
    have hD := (hasDerivAt_fderiv_flow hG hYs hYj hv1 Z₀ t).clm_apply (hasDerivAt_const t ζ)
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at hD
    rw [fderiv_eq_of_eqOn hV hGF hmem, hYx] at hD
    exact hD.hasDerivWithinAt
  · have hσI : σ * h ∈ Icc (-h) h := by
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    have hdZ : ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := contDiffAt_chartZ lam l σ ρ pr hb hw hne
    have hdiff : DifferentiableAt ℝ (chartZ lam l σ ρ pr) z := hdZ.differentiableAt (by norm_num)
    have hev : ∀ᶠ z' in 𝓝 z, chartZ lam l σ ρ pr z' ∈ O := hdiff.continuousAt.preimage_mem_nhds hO
    have hYd : DifferentiableAt ℝ (Y (σ * h)) Z₀ := ((hYs (σ * h)).differentiable (by simp)) Z₀
    have hEnd : ∀ᶠ z' in 𝓝 z, chartEnd lam 1000 l σ ρ pr z' = Y (σ * h) (chartZ lam l σ ρ pr z') :=
      hev.mono fun z' hz' => (hOprop _ hz').2 h hh.le le_rfl (σ * h) hσI
    set j0 : Fin (2 * n) := finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n))
    set j1 : Fin (2 * n) := finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n))
    have hdir := fderiv_chartZ_dirL lam l hl σ ρ pr hdiff ξ
    constructor
    · have hEq : (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) =ᶠ[𝓝 z]
          fun z' => pairVelCLM j0 j1 (Y (σ * h) (chartZ lam l σ ρ pr z')) :=
        hEnd.mono fun z' hz' => by
          dsimp only; rw [pairVelCLM_apply, ← hz']; rfl
      rw [fderiv_apply_of_eventuallyEq (pairVelCLM j0 j1) hEq hYd hdiff, hdir, pairVelCLM_apply]
    · have hEq : (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) =ᶠ[𝓝 z]
          fun z' => pairPosCLM j0 j1 (Y (σ * h) (chartZ lam l σ ρ pr z')) :=
        hEnd.mono fun z' hz' => by
          dsimp only; rw [pairPosCLM_apply, ← hz']; rfl
      rw [fderiv_apply_of_eventuallyEq (pairPosCLM j0 j1) hEq hYd hdiff, hdir, pairPosCLM_apply]

end KineticRiesz.Impl.LaneG.FailEnt
