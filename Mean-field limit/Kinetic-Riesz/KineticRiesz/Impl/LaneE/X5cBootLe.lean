module

public import KineticRiesz.Impl.LaneE.X5cBootAux
public import KineticRiesz.Impl.LaneE.X5cMu
public import KineticRiesz.Impl.LaneE.X5cUnifLe

/-!
# th:main approximation chain, X5c.2 below Coulomb (`s ≤ d - 2`): the bootstrap

Source l.9400-9407 (first case: the exit of `P` is excluded by eq:osgood), route PRD-43 (direct comparison
with the rough solution `Φ`). Constants `R₀, P₀` come from `Φ` and `g` only. `j₀` depends on `ε` only, and
holds for every horizon `T' ≤ T` and every solution `Φ'` of the normalized approximant `μ_j = u_j / a_j`.
The `j`-dependent Lipschitz constant `L'` of `Φ'` (H1) enters only the inverse map behind eq:densityP.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- X5c.2, below Coulomb. -/
theorem boot_le (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀) {g : Phase d → ℝ} {u : ℕ → Phase d → ℝ}
    (hgm : Measurable g) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j))
    (hu0 : ∀ j z, 0 ≤ u j z) (hug : ∀ j z, u j z ≤ g z)
    (ha : Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1))
    (T : ℝ) (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∃ (R₀ Λ₀ : ℝ≥0) (P₀ : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ T' : ℝ, T' ≤ T →
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => u j z / ∫ z, u j z) T' Φ' →
      (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T',
        LipschitzWith L' (rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T',
        (pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        (pushDensity f₀ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
      ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T', ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x -
          rieszField s ((pushDensity (fun z => u j z / ∫ z, u j z) Φ' t).map Prod.fst) x'‖ ≤
            Λ₀ * ‖x - x'‖) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  obtain ⟨RΦ, hRΦ⟩ := hΦ.density_bound
  have hM0 := mass_le_one hf₀
  have hBΦ := field_bound_sol hd1 hs0 hs1 hΦ hM0 hRΦ
  set P₀ : ℝ := superB d s RΦ 1 * |T| with hP₀def
  have hP₀ : 0 ≤ P₀ := mul_nonneg (superB_nonneg hs1 RΦ 1) (abs_nonneg T)
  have hPΦ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P₀ := fun t ht z => by
    have h1 := snd_sub_self_le hΦ hBΦ z ht
    have h2 : superB d s RΦ 1 * t ≤ P₀ :=
      mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self T)) (superB_nonneg hs1 RΦ 1)
    exact h1.trans h2
  set R₀ : ℝ≥0 := max RΦ (max (densPConst g 2 (P₀ + 1)) (densPConst g 1 (P₀ + 1))) with hR₀def
  refine ⟨R₀, 0, P₀, fun ε hε => ?_⟩
  set ε' := min ε (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨δ₀, hδ₀, hstab⟩ := stab_le_unif hd hs0 hsd T R₀ 1 hε'
  filter_upwards [eventually_mu hf₀ hgf hu hu0 hug ha,
    ha.eventually (Metric.closedBall_mem_nhds 1 (half_pos hδ₀))] with j hj hj2
  obtain ⟨-, hμg, hμP, ⟨Lμ, hLμ⟩, -, hL1⟩ := hj
  rw [Real.dist_eq] at hj2
  intro T' hT'T Φ' hΦ' hH1
  obtain ⟨L', hL'⟩ := hH1
  rcases lt_or_ge T' 0 with hneg | hT'0
  · have e : ∀ t, t ∉ Icc (0 : ℝ) T' := fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hneg)
    exact ⟨fun t ht => absurd ht (e t), fun t ht => absurd ht (e t), fun t ht => absurd ht (e t),
      fun _ t ht => absurd ht (e t)⟩
  obtain ⟨R', hR'⟩ := hΦ'.density_bound
  have hB' := field_bound_sol hd1 hs0 hs1 hΦ' (mass_le_one hμP) hR'
  have hμm : Measurable (fun z => u j z / ∫ z, u j z) := hLμ.continuous.measurable
  have hδ : ∫ z, |f₀ z - u j z / ∫ z, u j z| ≤ δ₀ := hL1.trans (by linarith)
  have hR2 : densPConst g 2 (P₀ + 1) ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR1 : densPConst g 1 (P₀ + 1) ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  -- improvement: increments `≤ P₀ + 1` on `[0, τ]` give displacement `≤ ε'` on `[0, τ]`
  have himp : ∀ τ ∈ Icc (0 : ℝ) T', (∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) →
      ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε' := by
    intro τ hτ hW
    have hτT : τ ≤ T := hτ.2.trans hT'T
    have hdens := dens_step hΦ' hL' hB' hgf hgm hμm hμg hsup hR2 hR1 hτ hW
    exact hstab τ hτT f₀ _ Φ Φ' hf₀.2.1 hμP.2.1 hf₀.1 hμP.1 (isRieszCharSol_mono hΦ hτT)
      (isRieszCharSol_mono hΦ' hτ.2) hM0 (mass_le_one hμP)
      (fun t ht => (hRΦ t ⟨ht.1, ht.2.trans hτT⟩).trans (smul_vol_mono (le_max_left _ _)))
      (fun t ht => (hdens t ht).2) (fun t ht => (hdens t ht).1) δ₀ hδ₀ le_rfl hδ
  -- continuation
  set B' : ℝ := superB d s R' 1 with hB'def
  have hB'0 : 0 ≤ B' := superB_nonneg hs1 R' 1
  have hη : 0 < 1 / (2 * (B' + 1)) := by positivity
  have hBη : B' * (1 / (2 * (B' + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hS := boot_induct hT'0 hη (fun t => ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1 / 2)
    (fun t => ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) (fun t h z => (h z).trans (by linarith))
    (fun z => by
      rw [KineticRiesz.Impl.IntFlow.flow_zero hΦ'.field_integrable hΦ'.flow_eq z hT'0, sub_self,
        norm_zero]
      linarith)
    (fun τ hτ hSτ t ht hτt htη z => by
      have h1 := snd_sub_le hΦ' hB' z hτ.1 hτt ht.2
      have h2 : ‖(Φ' t z).2 - z.2‖ ≤ ‖(Φ' t z).2 - (Φ' τ z).2‖ + ‖(Φ' τ z).2 - z.2‖ := by
        have := norm_add_le ((Φ' t z).2 - (Φ' τ z).2) ((Φ' τ z).2 - z.2)
        rwa [sub_add_sub_cancel] at this
      have h3 : B' * (t - τ) ≤ B' * (1 / (2 * (B' + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hB'0
      have h4 := hSτ z
      simp only [hB'def] at h3 hBη
      have h1' : ‖(Φ' t z).2 - (Φ' τ z).2‖ ≤ superB d s R' 1 * (t - τ) := h1
      linarith)
    (fun τ hτ hW t ht z => by
      have h1 := incr_le_of_disp (Φ t z) (Φ' t z) z
      have h2 := hPΦ t ⟨ht.1, ht.2.trans (hτ.2.trans hT'T)⟩ z
      have h3 := himp τ hτ hW t ht z
      have h4 : ε' ≤ 1 / 2 := min_le_right _ _
      linarith)
  have hW : ∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1 := fun t ht z =>
    (hS t ht z).trans (by linarith)
  have hdisp := himp T' ⟨hT'0, le_rfl⟩ hW
  have hdens := dens_step hΦ' hL' hB' hgf hgm hμm hμg hsup hR2 hR1 ⟨hT'0, le_rfl⟩ hW
  exact ⟨fun t ht z => (hdisp t ht z).trans (min_le_left _ _), hW, hdens,
    fun h2 => absurd h2 (not_lt.2 hsd)⟩

end KineticRiesz.Impl.LaneE.X5c
