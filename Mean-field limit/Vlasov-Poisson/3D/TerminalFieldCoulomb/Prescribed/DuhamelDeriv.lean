import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow
import TerminalFieldCoulomb.Prescribed.Tests
import TerminalFieldCoulomb.Prescribed.Brownian3

/-!
# Velocity derivative of the prescribed transition function (the corresponding source passage, the corresponding source passage, the corresponding source passage)

`norm_fderiv_velIn_le`: for `u(s, ·) = P_{s,t}(g ∘ pos)` with `g ∈ C¹` bounded and
`‖Dg‖ ≤ κ` for a continuous bounded *doubling* majorant `κ` (`κ(y') ≤ Λ κ(y)` when
`‖y' - y‖ ≤ r`), every derivative `D` of `u(s, ·)` at `z` satisfies
`|D (0, w)| ≤ Λ (t - s) e^{(1+B)(t-s)} ‖w‖ · P_{s,t}(κ ∘ pos)(z)`.
This is the source inequality `|∇_v u_j| ≤ C_T (t - s) P^j_{s,t} |∇h|` (the corresponding source passage, the corresponding source passage), proved without
differentiating under the expectation: the first variation `pres_first_variation` bounds the
displacement of the position coordinate pathwise, and the doubling property of the majorant
`κ(y) = C (|x - y| ∨ a)^{-3}` of `|∇h|` converts that displacement into a pathwise Lipschitz bound.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bm : ℝ≥0 → Ω → Space}
  {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- Pathwise displacement of the position coordinate under a velocity shift. -/
theorem norm_pos_presFlow_shift_le (hE : IsC1SpaceField E DE) {w : ℝ → Space} (hw : Continuous w)
    {Bd : ℝ} (hBd : 0 ≤ Bd) (hDE : ∀ r x, ‖DE r x‖ ≤ Bd) {s t : ℝ} (hst : s ≤ t) (z : Phase)
    (v : Space) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(presFlow E w s (z + ε • velIn v) t).pos - (presFlow E w s z t).pos‖ ≤
      (t - s) * Real.exp ((1 + Bd) * (t - s)) * (ε * ‖v‖) := by
  set c := (t - s) * Real.exp ((1 + Bd) * (t - s)) with hc
  have hderiv : ∀ θ : ℝ, ∃ J : Phase →L[ℝ] Phase,
      HasFDerivAt (fun z => presFlow E w s z t) J (z + θ • velIn v) ∧
        ‖posL.comp (J.comp velIn)‖ ≤ c := fun θ => by
    obtain ⟨J, h1, -, h3⟩ := pres_first_variation hE hw hBd hDE hst (z + θ • velIn v)
    exact ⟨J, h1, h3⟩
  choose J hJ hJb using hderiv
  have hγ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (presFlow E w s (z + θ • velIn v) t).pos)
      (posL (J θ (velIn v))) θ := by
    intro θ
    have h0 : HasDerivAt (fun θ : ℝ => z + θ • velIn v) (velIn v) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (velIn v)).const_add z
    exact (posL.hasFDerivAt.comp (z + θ • velIn v) (hJ θ)).comp_hasDerivAt θ h0
  have hbd : ∀ θ : ℝ, ‖posL (J θ (velIn v))‖ ≤ c * ‖v‖ := fun θ =>
    ((posL.comp ((J θ).comp velIn)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hJb θ) (norm_nonneg _))
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => (presFlow E w s (z + θ • velIn v) t).pos)
    (f' := fun θ => posL (J θ (velIn v))) (C := c * ‖v‖) (a := 0) (b := ε)
    (fun θ _ => (hγ θ).hasDerivWithinAt) (fun θ _ => hbd θ) ε ⟨hε, le_rfl⟩
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- **Velocity derivative of the transition function** (the corresponding source passage, the corresponding source passage): `|D (0, w)| ≤
Λ (t - s) e^{(1+B)(t-s)} ‖w‖ · P_{s,t}(κ ∘ pos)(z)` for every derivative `D` of
`z ↦ P_{s,t}(g ∘ pos)(z)`. -/
theorem norm_fderiv_velIn_le [IsProbabilityMeasure P] (hB : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) {Bd : ℝ} (hBd : 0 ≤ Bd) (hDE : ∀ r x, ‖DE r x‖ ≤ Bd)
    {g : Space → ℝ} (hg : ContDiff ℝ 1 g) {A : ℝ} (hgb : ∀ y, |g y| ≤ A)
    {κ : Space → ℝ} (hκc : Continuous κ) (hκ0 : ∀ y, 0 ≤ κ y) {K : ℝ} (hκb : ∀ y, κ y ≤ K)
    (hgκ : ∀ y, ‖fderiv ℝ g y‖ ≤ κ y) {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (hdbl : ∀ y y', ‖y' - y‖ ≤ r → κ y' ≤ Λ * κ y) {s t : ℝ} (hst : s ≤ t) (z : Phase)
    {D : Phase →L[ℝ] ℝ}
    (hD : HasFDerivAt (presTransition P Bm ν E s t (fun z => g z.pos)) D z) (w : Space) :
    |D (velIn w)| ≤ Λ * ((t - s) * Real.exp ((1 + Bd) * (t - s))) * ‖w‖ *
      presTransition P Bm ν E s t (fun z => κ z.pos) z := by
  set c := (t - s) * Real.exp ((1 + Bd) * (t - s)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (Real.exp_pos _).le
  set u := presTransition P Bm ν E s t (fun z => g z.pos) with hu
  have hgc : Continuous (fun z : Phase => g z.pos) := hg.continuous.comp continuous_pos
  have hκm : Continuous (fun z : Phase => κ z.pos) := hκc.comp continuous_pos
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  -- slope bound for small `ε > 0`
  set Mb := Λ * c * ‖w‖ * presTransition P Bm ν E s t (fun z => κ z.pos) z with hMb
  have hslope : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε⁻¹ • (u (z + ε • velIn w) - u z)‖ ≤ Mb := by
    have hεr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / (c * ‖w‖ + 1) :=
      eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (by positivity))
    filter_upwards [hεr, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : 0 < ε := hε0
    have hdisp : c * (ε * ‖w‖) ≤ r := by
      have h1 : ε * (c * ‖w‖ + 1) < r := by
        rwa [lt_div_iff₀ (by positivity)] at hε
      nlinarith [mul_nonneg hε0.le (mul_nonneg hc0 (norm_nonneg w))]
    -- pathwise bound
    have hpath : ∀ᵐ ω ∂P, |g (presFlow E (noisePath Bm ν ω) s (z + ε • velIn w) t).pos -
        g (presFlow E (noisePath Bm ν ω) s z t).pos| ≤
        Λ * (c * (ε * ‖w‖)) * κ (presFlow E (noisePath Bm ν ω) s z t).pos := by
      filter_upwards [hB.ae_continuous] with ω hω
      have hwc : Continuous (noisePath Bm ν ω) := by
        unfold noisePath
        exact (continuous_const (y := Real.sqrt (2 * ν))).smul
          (hω.comp continuous_real_toNNReal)
      set y := (presFlow E (noisePath Bm ν ω) s z t).pos
      set y' := (presFlow E (noisePath Bm ν ω) s (z + ε • velIn w) t).pos
      have hy : ‖y' - y‖ ≤ c * (ε * ‖w‖) :=
        norm_pos_presFlow_shift_le hE hwc hBd hDE hst z w hε0.le
      have hball : ∀ y'' ∈ closedBall y r, ‖fderiv ℝ g y''‖ ≤ Λ * κ y := fun y'' hy'' =>
        (hgκ y'').trans (hdbl y y'' (by simpa [dist_eq_norm] using hy''))
      have hy'm : y' ∈ closedBall y r := by
        rw [mem_closedBall, dist_eq_norm]; exact hy.trans hdisp
      have := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
        (fun y'' _ => hgd y'') hball (mem_closedBall_self hr.le) hy'm
      rw [← Real.norm_eq_abs]
      refine this.trans ?_
      calc Λ * κ y * ‖y' - y‖ ≤ Λ * κ y * (c * (ε * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hy (mul_nonneg hΛ (hκ0 _))
        _ = Λ * (c * (ε * ‖w‖)) * κ y := by ring
    have hint : ∀ z', Integrable (fun ω => g (presFlow E (noisePath Bm ν ω) s z' t).pos) P :=
      fun z' => Integrable.mono' (integrable_const A)
        (aestronglyMeasurable_presFlow hE.toIsLipSpaceField hB.1 hB.ae_continuous hgc s t z')
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
    have hintκ : Integrable (fun ω => κ (presFlow E (noisePath Bm ν ω) s z t).pos) P :=
      Integrable.mono' (integrable_const K)
        (aestronglyMeasurable_presFlow hE.toIsLipSpaceField hB.1 hB.ae_continuous hκm s t z)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hκ0 _)]; exact hκb _)
    have hdiff : u (z + ε • velIn w) - u z = ∫ ω, (g (presFlow E (noisePath Bm ν ω) s
        (z + ε • velIn w) t).pos - g (presFlow E (noisePath Bm ν ω) s z t).pos) ∂P := by
      rw [integral_sub (hint _) (hint _)]; rfl
    have hbound : |u (z + ε • velIn w) - u z| ≤
        Λ * (c * (ε * ‖w‖)) * presTransition P Bm ν E s t (fun z => κ z.pos) z := by
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hintκ.const_mul (Λ * (c * (ε * ‖w‖)))) ?_).trans ?_
      · filter_upwards [hpath] with ω hω
        rwa [Real.norm_eq_abs]
      · rw [integral_const_mul]; rfl
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε0, Real.norm_eq_abs]
    calc ε⁻¹ * |u (z + ε • velIn w) - u z|
        ≤ ε⁻¹ * (Λ * (c * (ε * ‖w‖)) * presTransition P Bm ν E s t (fun z => κ z.pos) z) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hε0.le)
      _ = Mb := by rw [hMb]; field_simp
  -- the derivative along `velIn w`
  have h0 : HasDerivAt (fun ε : ℝ => z + ε • velIn w) (velIn w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (velIn w)).const_add z
  have hder : HasDerivAt (fun ε : ℝ => u (z + ε • velIn w)) (D (velIn w)) 0 := by
    have hD' : HasFDerivAt u D (z + (0 : ℝ) • velIn w) := by simpa using hD
    exact hD'.comp_hasDerivAt (0 : ℝ) h0
  have htend := hder.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul, zero_smul, add_zero] at htend
  have hz : (fun ε : ℝ => u (z + ε • velIn w)) 0 = u z := by simp
  have := le_of_tendsto (htend.norm) (hslope.mono fun ε h => by
    simpa [hz] using h)
  simpa [Real.norm_eq_abs] using this

end TerminalFieldCoulomb.Prescribed
