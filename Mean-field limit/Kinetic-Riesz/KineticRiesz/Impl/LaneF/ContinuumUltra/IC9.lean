module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Aggregate

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter KineticRiesz
open KineticRiesz.Impl.LaneK.X7gGP5a KineticRiesz.Impl.LaneK.X7gJoint
open KineticRiesz.Impl.LaneI.X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

theorem group_weight_in_range {Λ : ℝ} (hΛ : 1 ≤ Λ) {k : ℕ}
    (hk : k < inversecubeGroupCount Λ) : (2 : ℝ) ^ k ≤ Λ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.log Λ / Real.log 2 := div_nonneg (Real.log_nonneg hΛ) hp.le
  have hk' : k ≤ ⌊Real.log Λ / Real.log 2⌋₊ :=
    Nat.lt_succ_iff.mp hk
  have hle : (k : ℝ) ≤ Real.log Λ / Real.log 2 := (Nat.cast_le.mpr hk').trans (Nat.floor_le h0)
  have h := Real.exp_le_exp.mpr ((le_div_iff₀ hp).mp hle)
  rwa [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.exp_log hΛ0] at h

/-- The original path integral is bounded by the actual source-label inverse-cube integral
plus the elapsed time. Uses the previously accepted Lagrangian field inequality. -/
theorem accel_le_time_plus_kernel {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z₀ : Phase d) :
    ENNReal.ofReal (accel s f Φ b z₀) ≤ ENNReal.ofReal b +
      ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z, ENNReal.ofReal (f₀ z) *
        ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) := by
  have hEc := (continuousOn_field_along hs0 hsd hb hf hΦ z₀).norm
  have hi : IntervalIntegrable (fun t => ‖rieszFieldSmooth s (f t) (Φ t z₀).1‖) volume 0 b :=
    hEc.intervalIntegrable_of_Icc hb.le
  unfold accel
  rw [intervalIntegral.integral_of_le hb.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
      (ae_of_all _ fun _ => norm_nonneg _)]
  have hMass : ∫⁻ z, ENNReal.ofReal (f₀ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp.2.1 (ae_of_all _ hp.1), hp.2.2,
      ENNReal.ofReal_one]
  have hm : AEMeasurable f₀ volume := hp.2.1.aestronglyMeasurable.aemeasurable
  calc
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) b, 1 +
        ∫⁻ z, ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      refine (ofReal_norm_rieszFieldSmooth_le hs0 hsd hc₀ hp.1 hb hf hΦ
        (Ioo_subset_Icc_self ht) z₀).trans ?_
      calc
        _ ≤ ∫⁻ z, ENNReal.ofReal (f₀ z) *
          (1 + ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ))) := by
            refine lintegral_mono fun z => ?_
            have hP0 : 0 ≤ sepNorm Φ z₀ t z ^ (-3 : ℝ) :=
              Real.rpow_nonneg (norm_nonneg _) _
            rw [mul_comm ‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖, ENNReal.ofReal_mul (hp.1 z),
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hP0]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (KineticRiesz.Impl.LaneI.X7gIC7Force.norm_rieszForce_le hs0 hs2 _)) _
        _ = _ := by simp_rw [mul_add,mul_one]; rw [lintegral_add_left' hm.ennreal_ofReal, hMass]
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]

/-- IC.9 exact statement of record. Quantifiers for the fixed constants and for the given
solution remain in their original order. -/
theorem inversecube_closing : (∀ {d : ℕ} (_hd : 4 ≤ d) {s : ℝ} (_hs0 : 0 < s) (_hs2 : s ≤ 2) (S E Tbar : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (_hp : IsProbDensity f₀) (_hc₀ : HasCompactSupport f₀)
      (_hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
      (_hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
      {b : ℝ} (_hb : 0 < b) (_hbT : b ≤ Tbar) {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (_hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
      {Λ : ℝ} (_hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ) (z : Phase d),
      1 + accel s f Φ b z ≤ C * (1 + Real.log (2 + Λ)) *
        Λ ^ max (((d : ℝ) - 3) / ((d : ℝ) - 1))
          ((d : ℝ) - ((d : ℝ) + 2 + 323 / 81) * (((d : ℝ) - 3) / ((d : ℝ) - 1)))) := by
  intro d hd s hs0 hs2 S E Tbar
  let T := max Tbar 0
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨C₀, hC₀⟩ := inversecube_tail_mass hd hs0 hs2 S E Tbar
  let D := max C₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  let U := IC9DensConstant d S * IC9UnitKernel d
  have hU : U ≠ ⊤ := ENNReal.mul_ne_top (IC9DensConstant_finite d S) (IC9UnitKernel_finite hd)
  let Csmall := ENNReal.ofReal T * (U + 1)
  let Cbig := ENNReal.ofReal T * U + ENNReal.ofReal (40 * D)
  let L₁ := 1 + (Real.log 2)⁻¹
  have hL₁ : 0 ≤ L₁ := by
    have hL₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  let CE := 1 + ENNReal.ofReal T + Csmall + Cbig * ENNReal.ofReal L₁
  have hCE : CE ≠ ⊤ := by
    unfold CE Csmall Cbig
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hU, ENNReal.one_ne_top⟩)⟩,
        ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU,
          ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top⟩
  refine ⟨CE.toReal, ?_⟩
  intro f₀ hp hc₀ hS hE b hb hbT f hf Φ hΦ Λ hΛ z₀
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨Yi, ctx⟩ := ic8Context_of_solution hs0 hsd hp hc₀ hb hf hΦ
  have hΛ1 : 1 ≤ Λ := (le_add_of_nonneg_right (KineticRiesz.Impl.LaneI.X7gIC9b.accel_nonneg
    hb.le f Φ z₀)).trans (hΛ z₀)
  let P := Λ ^ ClosingExp d
  let Q := 1 + Real.log (2 + Λ)
  have hQ : 1 ≤ Q := by
    unfold Q
    linarith [Real.log_nonneg (show 1 ≤ 2 + Λ by linarith)]
  have hP : 1 ≤ P := by
    have hk : 0 ≤ ClosingExp d :=
      (KineticRiesz.Impl.LaneD.X7g.inversecube_closing_exponents hd).1.trans (le_max_left _ _)
    exact Real.one_le_rpow hΛ1 hk
  let I := Finset.range (inversecubeGroupCount Λ)
  have hC (k : ℕ) (hk : k ∈ I) :
      ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t (2 ^ k),
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) ≤
        Cbig * ENNReal.ofReal P := by
    set W : ℝ := 2 ^ k
    have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
    have hWΛ : W ≤ Λ := group_weight_in_range hΛ1 (Finset.mem_range.1 hk)
    have hM : labelWeight f₀ (tailSet (accel s f Φ b) W) ≤
        ENNReal.ofReal D * ENNReal.ofReal (W ^ (-(1 + 323 / 81 : ℝ))) :=
      (hC₀ hp hc₀ hS hE hb hbT hf hΦ hW).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    have hGrp : (∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t W,
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ))) ≤
        Cbig * ENNReal.ofReal (Λ ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) *
          W ^ inversecubeGroupExp d (323 / 81)) := by
      have eC : ENNReal.ofReal T * IC9DensConstant d S * IC9UnitKernel d +
          ENNReal.ofReal (40 * D) = Cbig := by
        dsimp only [Cbig,U]
        rw [mul_assoc]
      rw [← eC]
      exact ic9_group_cost hd hs0 hs2 hp hS hb (T := T) (hbT.trans (le_max_left _ _)) hf hΦ ctx
        hD hW hWΛ z₀ hΛ hM
    exact hGrp.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (inversecube_group_bound (d := d) hΛ1 hW hWΛ)) Cbig)
  have hSum : (∑ k ∈ I, ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t (2 ^ k),
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ))) ≤
      Cbig * ENNReal.ofReal L₁ * ENNReal.ofReal Q * ENNReal.ofReal P := by
    refine (Finset.sum_le_sum hC).trans ?_
    simp only [Finset.sum_const, I, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    have hnum := ENNReal.ofReal_le_ofReal (inversecube_group_count_bound hΛ1)
    rw [ENNReal.ofReal_mul hL₁] at hnum
    have hnum' : ENNReal.ofReal (inversecubeGroupCount Λ : ℝ) ≤
        ENNReal.ofReal L₁ * ENNReal.ofReal Q := hnum
    calc
      _ ≤ (ENNReal.ofReal L₁ * ENNReal.ofReal Q) * (Cbig * ENNReal.ofReal P) :=
        mul_le_mul_left hnum' _
      _ = _ := by ac_rfl
  have hBase : ENNReal.ofReal (accel s f Φ b z₀) ≤
      ENNReal.ofReal T + Csmall + Cbig * ENNReal.ofReal L₁ * ENNReal.ofReal Q * ENNReal.ofReal P := by
    have h1 := accel_le_time_plus_kernel hs0 hs2 hsd hp hc₀ hb hf hΦ z₀
    have hbT0 : b ≤ T := hbT.trans (le_max_left Tbar 0)
    refine (h1.trans (add_le_add (ENNReal.ofReal_le_ofReal hbT0)
      (ic9_dyadic_decomposition hs0 hsd ctx.data_cont.measurable hb hf hΦ hΛ z₀))).trans ?_
    rw [add_assoc]
    exact add_le_add_right (add_le_add
      (ic9_small_cost hs0 hsd hp hS hb hbT0 hf hΦ ctx z₀) hSum) _
  have ha : 0 ≤ accel s f Φ b z₀ := KineticRiesz.Impl.LaneI.X7gIC9b.accel_nonneg hb.le f Φ z₀
  have hBoth : ENNReal.ofReal (1 + accel s f Φ b z₀) ≤
      CE * ENNReal.ofReal Q * ENNReal.ofReal P := by
    rw [ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one]
    have hQP : 1 ≤ ENNReal.ofReal Q * ENNReal.ofReal P := by
      simpa only [one_mul, ENNReal.ofReal_one] using
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hQ) (ENNReal.ofReal_le_ofReal hP))
    refine (add_le_add_right hBase 1).trans ?_
    have h0 : 1 + ENNReal.ofReal T + Csmall ≤ (1 + ENNReal.ofReal T + Csmall) *
        (ENNReal.ofReal Q * ENNReal.ofReal P) :=
      le_mul_of_one_le_right' hQP
    let QP := ENNReal.ofReal Q * ENNReal.ofReal P
    change _ ≤ ((1 + ENNReal.ofReal T + Csmall) + Cbig * ENNReal.ofReal L₁) *
      ENNReal.ofReal Q * ENNReal.ofReal P
    calc
      _ = (1 + ENNReal.ofReal T + Csmall) + (Cbig * ENNReal.ofReal L₁) * QP := by
        dsimp only [QP]
        ac_rfl
      _ ≤ (1 + ENNReal.ofReal T + Csmall) * QP + (Cbig * ENNReal.ofReal L₁) * QP :=
        add_le_add h0 le_rfl
      _ = _ := by
        rw [← add_mul]
        dsimp only [QP]
        rw [mul_assoc]
  rw [← ENNReal.ofReal_toReal hCE, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hQ)),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBoth
  exact hBoth

end KineticRiesz.Impl.LaneF.ContinuumUltra
