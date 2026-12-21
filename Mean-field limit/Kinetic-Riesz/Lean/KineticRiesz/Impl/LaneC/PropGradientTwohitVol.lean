module

public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Impl.LaneC.PropGradientTreeVol

/-!
# eq:twohit, second conjunct: the volume lemmas (source l.2061-2075)

- `twohit_vol`: a map `p ↦ (A₁ p, A₂ p)` that is, in the variables `(x, σ v)`, within `1/8` of the shear
  `(x, v) ↦ (x - τ v, v)` (`|τ| ≤ σ`) has `vol {|A₁| ≤ ρ₁, |A₂| ≤ ρ₂} ≤ A ρ₁^d ρ₂^d`
  ("Contraction gives a global change of variables. The two hits then restrict the outputs to balls").
- `fibre_shift_lintegral`: the change `v ↦ v - ζ U` at fixed `x` ("a global diffeomorphism with Jacobian
  comparable to one"), as an inequality of lower integrals.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

theorem volume_closedBall_pos_eq (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (closedBall (0 : Pos d) ρ) =
      ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal (volume (closedBall (0 : Pos d) 1)).toReal := by
  rw [ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have := Measure.addHaar_closedBall' (volume : Measure (Pos d)) (0 : Pos d) hρ
  rw [finrank_euclideanSpace_fin] at this
  exact this

theorem lintegral_ball_prod (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    ∫⁻ y : Phase d, (closedBall (0 : Pos d) ρ₁).indicator 1 y.1 *
        (closedBall (0 : Pos d) ρ₂).indicator 1 y.2 =
      ENNReal.ofReal (ρ₁ ^ d * ρ₂ ^ d * ((volume (closedBall (0 : Pos d) 1)).toReal) ^ 2) := by
  have e : (fun y : Phase d => (closedBall (0 : Pos d) ρ₁).indicator (1 : Pos d → ℝ≥0∞) y.1 *
      (closedBall (0 : Pos d) ρ₂).indicator (1 : Pos d → ℝ≥0∞) y.2) =
      (closedBall (0 : Pos d) ρ₁ ×ˢ closedBall (0 : Pos d) ρ₂).indicator 1 := by
    funext y
    by_cases h1 : y.1 ∈ closedBall (0 : Pos d) ρ₁ <;> by_cases h2 : y.2 ∈ closedBall (0 : Pos d) ρ₂ <;>
      simp [Set.indicator, h1, h2, Set.mem_prod]
  rw [e, lintegral_indicator_one (measurableSet_closedBall.prod measurableSet_closedBall),
    Measure.volume_eq_prod, Measure.prod_prod, volume_closedBall_pos_eq ρ₁ hρ₁,
    volume_closedBall_pos_eq ρ₂ hρ₂]
  have hc := ENNReal.toReal_nonneg (a := volume (closedBall (0 : Pos d) 1))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The two-output change of variables** (l.2063-2075). -/
theorem twohit_vol (d : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ {σ τ : ℝ}, 0 < σ → |τ| ≤ σ →
    ∀ A₁ A₂ : Phase d → Pos d,
    (∀ p p' : Phase d, ‖(A₁ p' - A₁ p) - ((p' - p).1 - τ • (p' - p).2)‖ ≤
      1 / 8 * max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖)) →
    (∀ p p' : Phase d, σ * ‖(A₂ p' - A₂ p) - (p' - p).2‖ ≤
      1 / 8 * max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖)) →
    ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ →
    ∫⁻ p, (closedBall (0 : Pos d) ρ₁).indicator 1 (A₁ p) * (closedBall (0 : Pos d) ρ₂).indicator 1 (A₂ p) ≤
      ENNReal.ofReal (A * ρ₁ ^ d * ρ₂ ^ d) := by
  obtain ⟨A₀, hA₀⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_rescaled d
  set cB : ℝ := (volume (closedBall (0 : Pos d) 1)).toReal with hcB
  have hcB0 : 0 ≤ cB := ENNReal.toReal_nonneg
  set K : ℝ := ((((A₀ * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d)).toReal) with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨K * cB ^ 2 + 1, by positivity, ?_⟩
  intro σ τ hσ hτ A₁ A₂ h1 h2 ρ₁ ρ₂ hρ₁ hρ₂
  set Φ : Phase d → Phase d := fun a => (A₁ (a.1, σ⁻¹ • a.2), σ • A₂ (a.1, σ⁻¹ • a.2)) with hΦ
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hshear : ∀ z z' : Phase d, ‖(Φ z' - Φ z) - (1 : ℝ) • ((z' - z).1 + (-(τ / σ)) • (z' - z).2,
      (z' - z).2)‖ ≤ (1 / 4) * ‖z' - z‖ := by
    intro z z'
    set p : Phase d := (z.1, σ⁻¹ • z.2)
    set p' : Phase d := (z'.1, σ⁻¹ • z'.2)
    have hp1 : (p' - p).1 = (z' - z).1 := rfl
    have hp2 : (p' - p).2 = σ⁻¹ • (z' - z).2 := by
      simp only [p, p', Prod.snd_sub, smul_sub]
    have hm : max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖) = ‖z' - z‖ := by
      rw [hp1, hp2, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, ← mul_assoc,
        mul_inv_cancel₀ hσ0, one_mul, Prod.norm_def]
    have e1 : (Φ z' - Φ z).1 - ((z' - z).1 + (-(τ / σ)) • (z' - z).2) =
        (A₁ p' - A₁ p) - ((p' - p).1 - τ • (p' - p).2) := by
      rw [hp1, hp2, smul_smul, show τ * σ⁻¹ = τ / σ by ring, neg_smul, ← sub_eq_add_neg]
      rfl
    have e2 : (Φ z' - Φ z).2 - (z' - z).2 = σ • ((A₂ p' - A₂ p) - (p' - p).2) := by
      rw [hp2, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
      rfl
    have en : ‖(Φ z' - Φ z) - (1 : ℝ) • ((z' - z).1 + (-(τ / σ)) • (z' - z).2, (z' - z).2)‖ =
        max ‖(Φ z' - Φ z).1 - ((z' - z).1 + (-(τ / σ)) • (z' - z).2)‖
          ‖(Φ z' - Φ z).2 - (z' - z).2‖ := by
      rw [one_smul, Prod.norm_def]; rfl
    rw [en, e1, e2, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    have a1 := h1 p p'
    have a2 := h2 p p'
    rw [hm] at a1 a2
    have hn : 0 ≤ ‖z' - z‖ := norm_nonneg _
    refine max_le (by linarith) (by linarith)
  have hc : |-(τ / σ)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_of_pos hσ, div_le_one hσ]; exact hτ
  obtain ⟨hanti, hlip⟩ := KineticRiesz.Impl.LaneC.PairFlow.antilipschitz_of_near_shear
    (σ := 1) (c := -(τ / σ)) (by simp) hc hshear
  set G : Phase d → ℝ≥0∞ := fun y => (closedBall (0 : Pos d) ρ₁).indicator 1 y.1 *
    (closedBall (0 : Pos d) ρ₂).indicator 1 y.2 with hG
  have hGm : Measurable G :=
    ((measurable_one.indicator measurableSet_closedBall).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_closedBall).comp measurable_snd)
  have key := hA₀ hanti hlip hσ hGm
  have hcomp : ∀ z : Phase d, G ((Φ (z.1, σ • z.2)).1, σ⁻¹ • (Φ (z.1, σ • z.2)).2) =
      (closedBall (0 : Pos d) ρ₁).indicator 1 (A₁ z) * (closedBall (0 : Pos d) ρ₂).indicator 1 (A₂ z) := by
    intro z
    simp only [hG, hΦ, smul_smul, inv_mul_cancel₀ hσ0, one_smul]
  simp only [hcomp] at key
  refine key.trans ?_
  rw [hG, lintegral_ball_prod ρ₁ ρ₂ hρ₁ hρ₂]
  have hKe : (((A₀ * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d)) = ENNReal.ofReal K := by
    rw [hK, ENNReal.ofReal_toReal (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  rw [hKe, ← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ ρ₁ ^ d * ρ₂ ^ d := by positivity
  nlinarith

/-- **The velocity shift at fixed position** (l.2041-2045): if `v ↦ ζ U(x, v)` is `1/2`-Lipschitz for each `x`,
then `∫ F(x, v - ζ U(x,v)) ≤ A ∫ F`. -/
theorem fibre_shift_lintegral (d : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (U : Phase d → Pos d) (ζ : ℝ), Continuous U →
    (∀ (x v v' : Pos d), ‖ζ • (U (x, v) - U (x, v'))‖ ≤ 1 / 2 * ‖v - v'‖) →
    ∀ F : Phase d → ℝ≥0∞, Measurable F →
    ∫⁻ z, F (z.1, z.2 - ζ • U z) ≤ ENNReal.ofReal A * ∫⁻ z, F z := by
  obtain ⟨A₀, hA₀⟩ := vol_preimage_antilip (E := Pos d) (volume : Measure (Pos d))
  set K : ℝ := ((((A₀ * 2 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ (Pos d)).toReal) with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨K + 1, by positivity, ?_⟩
  intro U ζ hU hlip F hF
  have hKe : (((A₀ * 2 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ (Pos d)) ≤ ENNReal.ofReal (K + 1) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact ENNReal.ofReal_le_ofReal (by rw [← hK]; linarith)
  have hgm : Measurable fun z : Phase d => ((z.1, z.2 - ζ • U z) : Phase d) :=
    (continuous_fst.prodMk (continuous_snd.sub (hU.const_smul ζ))).measurable
  rw [Measure.volume_eq_prod, lintegral_prod (fun z : Phase d => F (z.1, z.2 - ζ • U z))
      (hF.comp hgm).aemeasurable,
    lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul _ hF.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  set g : Pos d → Pos d := fun v => v - ζ • U (x, v) with hg
  have hgc : Continuous g := continuous_id.sub ((hU.comp (continuous_const.prodMk continuous_id)).const_smul ζ)
  have hanti : AntilipschitzWith 2 g := by
    refine AntilipschitzWith.of_le_mul_dist fun v v' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h := hlip x v v'
    have e : g v - g v' = (v - v') - ζ • (U (x, v) - U (x, v')) := by
      simp only [hg, smul_sub]; abel
    rw [e]
    have := norm_sub_norm_le (v - v') (ζ • (U (x, v) - U (x, v')))
    push_cast
    linarith
  have hFx : Measurable fun v : Pos d => F (x, v) := hF.comp measurable_prodMk_left
  have hmap : ∫⁻ v, F (x, g v) = ∫⁻ v, F (x, v) ∂(Measure.map g volume) :=
    (lintegral_map hFx hgc.measurable).symm
  simp only [hg] at hmap
  rw [hmap, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' ?_ le_rfl
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.map_apply hgc.measurable hS, Measure.smul_apply, smul_eq_mul]
  refine (hA₀ hanti S).trans ?_
  gcongr

end KineticRiesz.Impl.LaneC.PropGradientAux
