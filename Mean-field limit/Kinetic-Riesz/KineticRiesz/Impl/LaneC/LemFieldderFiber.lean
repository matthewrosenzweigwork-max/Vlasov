module

public import KineticRiesz.Impl.LaneC.PairFlow

/-!
# Fiberwise changes of variables for the shifted hits (sec:geometry)

Consumer: the shifted cases of sec:geometry. "change `v` to `v - ζU`" (l.2041-2045) and "changing
`x` to `Y(u)` at fixed `v`" (l.2055-2056) are changes of variables in one `d`-dimensional fiber.
Contents:
- `pos_lintegral_comp_le_of_antilipschitz`: the `d`-dimensional analogue of
  `PairFlow.lintegral_comp_le_of_antilipschitz`;
- `lipschitz_of_calm`: pointwise calmness everywhere implies a global Lipschitz bound. This is how
  the pointwise `CalmX`/`CalmV` bounds of eq:UD/eq:ED, valid along a whole fiber, are consumed.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz

variable {d : ℕ}

/-- Volume of preimages under an antilipschitz self-map of `Pos d`. -/
theorem pos_volume_preimage_le_of_antilipschitz (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0}
    {Φ : Pos d → Pos d}, AntilipschitzWith K Φ → ∀ S : Set (Pos d),
      volume (Φ ⁻¹' S) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ d * volume S := by
  set eL : Pos d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  set eM : (Fin d → ℝ) ≃ᵐ Pos d := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  refine ⟨‖(eL : Pos d →L[ℝ] (Fin d → ℝ))‖₊ * ‖(eL.symm : (Fin d → ℝ) →L[ℝ] Pos d)‖₊, ?_⟩
  intro K Φ hΦ S
  have hL : AntilipschitzWith ‖(eL.symm : (Fin d → ℝ) →L[ℝ] Pos d)‖₊ eL :=
    (eL.symm : (Fin d → ℝ) →L[ℝ] Pos d).lipschitz.to_rightInverse (fun z => eL.symm_apply_apply z)
  have hLs : AntilipschitzWith ‖(eL : Pos d →L[ℝ] (Fin d → ℝ))‖₊ eL.symm :=
    (eL : Pos d →L[ℝ] (Fin d → ℝ)).lipschitz.to_rightInverse (fun z => eL.apply_symm_apply z)
  set Ψ : (Fin d → ℝ) → (Fin d → ℝ) := eL ∘ Φ ∘ eL.symm
  have hΨ : AntilipschitzWith (‖(eL : Pos d →L[ℝ] (Fin d → ℝ))‖₊ * K *
      ‖(eL.symm : (Fin d → ℝ) →L[ℝ] Pos d)‖₊) Ψ := hL.comp (hΦ.comp hLs)
  have hmp : MeasurePreserving eM := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm
  have heM : ∀ x, eM x = eL.symm x := fun x => rfl
  have hpre : eM ⁻¹' (Φ ⁻¹' S) = Ψ ⁻¹' (eM ⁻¹' S) := by
    ext x
    simp only [mem_preimage, Ψ, Function.comp_apply, heM, ContinuousLinearEquiv.symm_apply_apply]
  have key := hΨ.hausdorffMeasure_preimage_le (Nat.cast_nonneg (Fintype.card (Fin d)))
    (eM ⁻¹' S)
  have hH : (μH[(Fintype.card (Fin d) : ℝ)] : Measure (Fin d → ℝ)) = volume :=
    hausdorffMeasure_pi_real
  rw [hH] at key
  rw [← hmp.measure_preimage_equiv, hpre, ← hmp.measure_preimage_equiv S]
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [ENNReal.rpow_natCast]
  simp only [Fintype.card_fin]
  congr 1
  push_cast
  ring

/-- Integral form: `∫ G ∘ Φ ≤ (AK)^d ∫ G` on `Pos d`. -/
theorem pos_lintegral_comp_le_of_antilipschitz (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0}
    {Φ : Pos d → Pos d}, AntilipschitzWith K Φ → Measurable Φ →
      ∀ {G : Pos d → ℝ≥0∞}, Measurable G →
        ∫⁻ v, G (Φ v) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ d * ∫⁻ v, G v := by
  obtain ⟨A, hA⟩ := pos_volume_preimage_le_of_antilipschitz d
  refine ⟨A, fun {K Φ} hΦ hΦm {G} hG => ?_⟩
  rw [← lintegral_map hG hΦm, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' ?_ le_rfl
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.map_apply hΦm hS, Measure.smul_apply, smul_eq_mul]
  exact hA hΦ S

/-- Calmness at every point gives a global Lipschitz bound. -/
theorem lipschitz_of_calm {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] {F : E → V} {L : ℝ}
    (hF : ∀ a, ∀ᶠ b in 𝓝 a, ‖F b - F a‖ ≤ L * ‖b - a‖) (a b : E) :
    ‖F b - F a‖ ≤ L * ‖b - a‖ := by
  set g : ℝ → V := fun s => F (a + s • (b - a)) - F a with hg
  set c := ‖b - a‖ with hc
  have hpath : Continuous fun s : ℝ => a + s • (b - a) := by fun_prop
  -- `F` is continuous (calmness forces continuity)
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun y => |L| * ‖y - x‖) (𝓝 x) (𝓝 0) := by
      have : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
        exact tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 x))
      simpa using this.const_mul |L|
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [hF x] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have hgc : Continuous g := (hFc.comp hpath).sub continuous_const
  have key : ∀ ε > 0, ∀ ⦃s⦄, s ∈ Icc (0 : ℝ) 1 → ‖g s‖ ≤ (L * c + ε) * s := by
    intro ε hε
    refine image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary (f' := fun _ => L * c)
      (B := fun s => (L * c + ε) * s) (B' := fun _ => L * c + ε)
      hgc.continuousOn ?_ ?_ (by fun_prop) ?_ (fun _ _ _ => by linarith)
    · intro x _ r hr
      have h1 : Tendsto (fun z : ℝ => a + z • (b - a)) (𝓝[>] x) (𝓝 (a + x • (b - a))) :=
        (hpath.tendsto x).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ z in 𝓝[>] x, slope (norm ∘ g) x z < r := by
        filter_upwards [h1.eventually (hF (a + x • (b - a))), self_mem_nhdsWithin] with z hz hzx
        have hzx' : 0 < z - x := sub_pos.2 hzx
        have e1 : a + z • (b - a) - (a + x • (b - a)) = (z - x) • (b - a) := by
          rw [sub_smul]; abel
        rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hzx'] at hz
        have e2 : g z = g x + (F (a + z • (b - a)) - F (a + x • (b - a))) := by
          simp only [hg]; abel
        have h3 : ‖g z‖ - ‖g x‖ ≤ L * c * (z - x) := by
          rw [e2]
          calc ‖g x + (F (a + z • (b - a)) - F (a + x • (b - a)))‖ - ‖g x‖
              ≤ ‖F (a + z • (b - a)) - F (a + x • (b - a))‖ := by
                linarith [norm_add_le (g x) (F (a + z • (b - a)) - F (a + x • (b - a)))]
            _ ≤ L * ((z - x) * c) := hz
            _ = L * c * (z - x) := by ring
        rw [slope_def_field]
        simp only [Function.comp_apply]
        rw [div_lt_iff₀ hzx']
        nlinarith
      exact hev.frequently
    · simp [hg]
    · intro x _
      have := ((hasDerivWithinAt_id x (Ici x)).const_mul (L * c + ε))
      simpa using this
  have h1 : ‖g 1‖ ≤ L * c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ε hε (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    linarith
  have hg1 : g 1 = F b - F a := by simp [hg]
  rw [← hg1]; exact h1

/-- Velocity-fiber change of variables: if `v ↦ φ x v` is `K`-antilipschitz for every `x`, then
`∫ G(x, φ x v) ≤ (AK)^d ∫ G`. -/
theorem lintegral_fiber_vel_le (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0} {φ : Pos d → Pos d → Pos d},
    (∀ x, AntilipschitzWith K (φ x)) → Measurable (fun z : Phase d => φ z.1 z.2) →
      ∀ {G : Phase d → ℝ≥0∞}, Measurable G →
        ∫⁻ z : Phase d, G (z.1, φ z.1 z.2) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ d * ∫⁻ z, G z := by
  obtain ⟨A, hA⟩ := pos_lintegral_comp_le_of_antilipschitz d
  refine ⟨A, fun {K φ} hφ hφm {G} hG => ?_⟩
  have hφx : ∀ x, Measurable (φ x) := fun x =>
    hφm.comp (measurable_const.prodMk measurable_id)
  have hGx : ∀ x, Measurable fun v => G (x, v) := fun x =>
    hG.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable fun z : Phase d => G (z.1, φ z.1 z.2) := hG.comp (measurable_fst.prodMk hφm)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hG.aemeasurable,
    ← lintegral_const_mul _ (hG.lintegral_prod_right')]
  refine lintegral_mono fun x => ?_
  exact hA (hφ x) (hφx x) (hGx x)

/-- Position-fiber change of variables: if `x ↦ φ v x` is `K`-antilipschitz for every `v`, then
`∫ G(φ v x, v) ≤ (AK)^d ∫ G`. -/
theorem lintegral_fiber_pos_le (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0} {φ : Pos d → Pos d → Pos d},
    (∀ v, AntilipschitzWith K (φ v)) → Measurable (fun z : Phase d => φ z.2 z.1) →
      ∀ {G : Phase d → ℝ≥0∞}, Measurable G →
        ∫⁻ z : Phase d, G (φ z.2 z.1, z.2) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ d * ∫⁻ z, G z := by
  obtain ⟨A, hA⟩ := pos_lintegral_comp_le_of_antilipschitz d
  refine ⟨A, fun {K φ} hφ hφm {G} hG => ?_⟩
  have hφv : ∀ v, Measurable (φ v) := fun v =>
    hφm.comp (measurable_id.prodMk measurable_const)
  have hGv : ∀ v, Measurable fun x => G (x, v) := fun v =>
    hG.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable fun z : Phase d => G (φ z.2 z.1, z.2) := hG.comp (hφm.prodMk measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable,
    lintegral_prod_symm _ hG.aemeasurable, ← lintegral_const_mul _ (hG.lintegral_prod_left')]
  refine lintegral_mono fun v => ?_
  exact hA (hφ v) (hφv v) (hGv v)

/-- A `1/2`-Lipschitz perturbation of the identity is `2`-antilipschitz. -/
theorem antilipschitz_sub_of_half {S : Pos d → Pos d}
    (hS : ∀ a b, ‖S a - S b‖ ≤ 1 / 2 * ‖a - b‖) : AntilipschitzWith 2 (fun v => v - S v) := by
  refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have e : a - S a - (b - S b) = (a - b) - (S a - S b) := by abel
  rw [e]
  have h1 := norm_sub_norm_le (a - b) (S a - S b)
  linarith [hS a b]

end KineticRiesz.Impl.LaneC.LemFieldderAux
