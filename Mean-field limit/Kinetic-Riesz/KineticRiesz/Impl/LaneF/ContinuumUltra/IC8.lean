module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC8Physical
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC8Scalar
public import KineticRiesz.Impl.LaneI.X7gHBofHS
public import KineticRiesz.Impl.LaneK.X7gJoint

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter KineticRiesz
open KineticRiesz.Impl.LaneI X7gIC5 KineticRiesz.Impl.LaneK.X7gJoint KineticRiesz.Impl.LaneK.X7gGP5a
open scoped ENNReal NNReal

variable {d : ℕ}

theorem slab_volume_prod (b : ℝ) :
    (volume : Measure (ℝ × Pos d)).restrict (Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d))) =
      (timeSlab b).prod volume := by
  rw [timeSlab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem ic8_univ_cost_eq {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi) :
    phaseCost (s := s) (b := b) f₀ f Φ univ =
      ∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f q.1) q.2 * ‖rieszFieldSmooth s (f q.1) q.2‖) := by
  let R : ℝ × Pos d → ℝ≥0∞ := Function.uncurry (labelDensityE univ f₀ Yi)
  let E : ℝ × Pos d → ℝ≥0∞ :=
    fun q => ‖rieszFieldSmooth s (f (pr b hb q.1)) q.2‖ₑ
  have hmR : Measurable R := measurable_labelDensityE MeasurableSet.univ
    ctx.data_cont.measurable ctx.cont.measurable
  have hmE : Measurable E := (continuous_field_pr hs0 hsd hb hf).measurable.enorm
  have hE : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x, E (t,x) = ‖rieszFieldSmooth s (f t) x‖ₑ :=
    fun t ht x => by simp [E, pr_eq_self hb (Ioo_subset_Icc_self ht)]
  rw [← ic8_context_cost hs0 hsd hn hb hf hΦ ctx MeasurableSet.univ]
  calc
    _ = ∫⁻ t, (∫⁻ x, R (t,x) * E (t,x)) ∂(timeSlab b) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
      exact lintegral_congr fun x => by rw [hE t ht x]; rfl
    _ = ∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)), R q * E q := by
      rw [slab_volume_prod]
      have hp : Measurable (fun q => R q * E q) := hmR.mul hmE
      exact (lintegral_prod _ hp.aemeasurable).symm
    _ = _ := by
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq => ?_
      have ht := Ioo_subset_Icc_self hq.1
      rw [show R q = ENNReal.ofReal (spatialDensity (f q.1) q.2) from ctx.fullDensity q.1 ht q.2,
        show E q = ‖rieszFieldSmooth s (f q.1) q.2‖ₑ from hE q.1 hq.1 q.2,
        ← ofReal_norm, ← ENNReal.ofReal_mul ((ctx.space q.1 ht).2.2 q.2)]

theorem ic8_tailLp {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {S C : ℝ} {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
    (_hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi)
    (hC : ∀ lam : ℝ, 1 ≤ lam →
      (∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (labelDensity (tailSet (accel s f Φ b) lam) f₀ Yi 0 q.1) q.2) ^
          (((d : ℝ) + 3) / d)) ^ ((d : ℝ) / ((d : ℝ) + 3)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (lam ^ (-(1 : ℝ) / ((d : ℝ) + 3))) *
          (∫⁻ z in tailSet (accel s f Φ b) lam, ENNReal.ofReal (accel s f Φ b z * f₀ z)) ^
            (((d : ℝ) + 1) / ((d : ℝ) + 3)))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    (densityTimeMoment (((d : ℝ) + 3) / d) b
      (Function.uncurry (labelDensityE (tailSet (accel s f Φ b) lam) f₀ Yi))) ^
        (1 / (((d : ℝ) + 3) / (d : ℝ))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (lam ^ (-1 / ((d : ℝ) + 3))) *
        (phaseCost (s := s) (b := b) f₀ f Φ (tailSet (accel s f Φ b) lam)) ^ (((d : ℝ) + 1) / ((d : ℝ) + 3)) := by
  have hd0 : (0 : ℝ) < d := by linarith
  set A := tailSet (accel s f Φ b) lam
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_accel hs0 hsd hb hf hΦ)
  have hm := measurable_labelDensityE hA ctx.data_cont.measurable ctx.cont.measurable
  have hp0 : 0 ≤ ((d : ℝ) + 3) / d := by positivity
  have hgal := galilean_moment_eq hs0 hsd hp.1 hc₀ hb hf hΦ ctx.cont ctx.inv hA 0 hp0
  have hJ : (∫⁻ z in A, ENNReal.ofReal (accel s f Φ b z * f₀ z)) =
      phaseCost (s := s) (b := b) f₀ f Φ A :=
    lintegral_congr fun _ => by rw [mul_comm]
  unfold densityTimeMoment
  rw [← lintegral_prod _ (hm.pow_const _).aemeasurable, ← slab_volume_prod]
  change (∫⁻ q : ℝ × Pos d in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
      labelDensityE A f₀ Yi q.1 q.2 ^ (((d : ℝ) + 3) / d)) ^ (1 / (((d : ℝ) + 3) / d)) ≤ _
  rw [hgal, one_div_div, ← hJ]
  have hEq : (∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
      ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi 0 q.1) q.2 ^ (((d : ℝ) + 3) / d))) =
      ∫⁻ q in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi 0 q.1) q.2) ^ (((d : ℝ) + 3) / d) := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ => ?_
    have hnn : 0 ≤ spatialDensity (labelDensity A f₀ Yi 0 q.1) q.2 :=
      integral_nonneg fun v => indicator_nonneg (fun z _ => hp.1 z) _
    exact (ENNReal.ofReal_rpow_of_nonneg hnn hp0).symm
  rw [hEq]
  exact hC lam hlam

/-- IC.8 statement of record. The bound is uniform before the datum, and is for the
original transported tail labels, with the manuscript's second bootstrap exponent `323/81`. -/
theorem inversecube_tail_mass : (∀ {d : ℕ} (_hd : 4 ≤ d) {s : ℝ} (_hs0 : 0 < s) (_hs2 : s ≤ 2) (S E Tbar : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (_hp : IsProbDensity f₀) (_hc₀ : HasCompactSupport f₀)
      (_hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
      (_hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
      {b : ℝ} (_hb : 0 < b) (_hbT : b ≤ Tbar) {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (_hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {lam : ℝ} (_hlam : 1 ≤ lam),
      ∫⁻ z in tailSet (accel s f Φ b) lam, ENNReal.ofReal (f₀ z) ≤
        ENNReal.ofReal C * ENNReal.ofReal (lam ^ (-(1 + (323 / 81 : ℝ))))) := by
  intro d hd s hs0 hs2 S E Tbar
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hsd : s + 1 < (d : ℝ) := by linarith
  set θ := 3 / (d : ℝ)
  set ξ := -1 / ((d : ℝ) + 3)
  set β := ((d : ℝ) + 1) / ((d : ℝ) + 3)
  set p := ((d : ℝ) + 3) / (d : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hd0).2 (by linarith)
  have hβ0 : 0 ≤ β := by positivity
  obtain ⟨C7, hC7⟩ := tail_force_le hd hs0 hs2 S E Tbar
  obtain ⟨C5, hC5⟩ := label_serre_bound hs0 hsd S
  obtain ⟨H, hH, hAbs⟩ := ic8_physical_step (d := d) hd
  let T := max Tbar 0
  let A := (IC8LowConstant d s S).toReal
  let C₀ := max C7 0
  let K := max C5 0
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨c,L₀,hc,hL₀,hCut⟩ := small_cutoff A T hA (le_max_right _ _)
  let C := 2 * H * K ^ θ * K
  obtain ⟨D, hD, hDecay⟩ := inversecube_two_boosts hd (C := C) (J₀ := C₀)
    (by positivity) hC₀ hc hL₀ (fun lam hlam => (hCut lam hlam).1)
  refine ⟨D, ?_⟩
  intro f₀ hp hc₀ hS hE b hb hbT f hf Φ hΦ lam hlam
  obtain ⟨Yi, ctx⟩ := ic8Context_of_solution hs0 hsd hp hc₀ hb hf hΦ
  have hB := X7gHBofHS.hB_of_hS hp hS
  have hAll : phaseCost (s := s) (b := b) f₀ f Φ univ ≤ ENNReal.ofReal C₀ :=
    (ic8_univ_cost_eq hs0 hsd hp.1 hb hf hΦ ctx).trans_le
      ((hC7 hp hc₀ hB hE hb hbT hf).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  let j := fun a => phaseCost (s := s) (b := b) f₀ f Φ (tailSet (accel s f Φ b) a)
  let J := fun a => (j a).toReal
  have hjN (a : ℝ) : j a ≤ ENNReal.ofReal C₀ :=
    (lintegral_mono_set (subset_univ (tailSet (accel s f Φ b) a))).trans hAll
  have hjF (a : ℝ) : ENNReal.ofReal (J a) = j a :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hjN a))
  have hJ (a : ℝ) (_ha : 1 ≤ a) : 0 ≤ J a ∧ J a ≤ C₀ :=
    ⟨ENNReal.toReal_nonneg, by
      simpa only [ENNReal.toReal_ofReal hC₀, J] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hjN a)⟩
  have hBound (a : ℝ) (ha : 1 ≤ a) :
      (densityTimeMoment p b (Function.uncurry (labelDensityE (tailSet
        (accel s f Φ b) a) f₀ Yi))) ^ (1 / p) ≤
        ENNReal.ofReal K * ENNReal.ofReal (a ^ ξ) * (j a) ^ β := by
    refine (ic8_tailLp hs0 hsd (S := S) (C := C5) hp hc₀ hS hb hf hΦ ctx ?_ ha).trans ?_
    · exact fun a ha => hC5 hp.1 hc₀ hS hb hf hΦ ctx.inv ha
    · exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _
  have hstep : ∀ a, L₀ ≤ a →
      J a ≤ C * (J a / a) ^ (1 - θ) * (a ^ ξ * J a ^ β) ^ θ *
        (c * a ^ (1 / 3 : ℝ)) ^ ξ * J (c * a ^ (1 / 3 : ℝ)) ^ β := by
    intro a ha
    have ha1 := hL₀.trans ha
    obtain ⟨hL, hsmall⟩ := hCut a ha
    set L := c * a ^ (1 / 3 : ℝ)
    have hbsmall : b * (A * L ^ (3 : ℝ) + 1) ≤ a / 2 :=
      (mul_le_mul_of_nonneg_right (hbT.trans (le_max_left _ _)) (by positivity)).trans hsmall
    have h := hAbs hs0 hs2 S hp hS hb hf hΦ ctx ha1 hL
    have eex (x : ℝ≥0∞) : x ^ (θ / p) = (x ^ (1 / p)) ^ θ := by
      rw [← ENNReal.rpow_mul, div_eq_mul_inv, one_div, mul_comm θ]
    change j a ≤ ENNReal.ofReal b * (IC8LowConstant d s S * ENNReal.ofReal (L ^ (3 : ℝ)) + 1) *
      (j a / ENNReal.ofReal a) +
      ENNReal.ofReal H * (j a / ENNReal.ofReal a) ^ (1 - θ) *
        (densityTimeMoment p b (Function.uncurry (labelDensityE
          (tailSet (accel s f Φ b) a) f₀ Yi))) ^ (θ / p) *
        (densityTimeMoment p b (Function.uncurry (labelDensityE
          (tailSet (accel s f Φ b) L) f₀ Yi))) ^ (1 / p) at h
    rw [eex] at h
    have h' := h.trans (add_le_add_right (mul_le_mul'
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hBound a ha1) hθ0) _)
      (hBound L hL)) _)
    rw [← hjF a, ← hjF L, ← ENNReal.ofReal_toReal
      (IC8LowConstant_finite (S := S) hs0.le hsd)] at h'
    exact real_absorb_tail (hJ a ha1).1 (hJ L hL).1 hb.le hA hH.le hK
      (zero_lt_one.trans_le ha1) (zero_lt_one.trans_le hL) hθ0 hθ1 hβ0 hbsmall h'
  have hrate := hDecay J hJ hstep lam hlam
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have ham := measurable_accel hs0 hsd hb hf hΦ
  have hmass : labelWeight f₀ (tailSet (accel s f Φ b) lam) ≤ j lam / ENNReal.ofReal lam :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hlam0).ne') (Or.inl ENNReal.ofReal_ne_top)).2
      (by simpa only [j, labelWeight, phaseCost, tailSet, mul_comm (ENNReal.ofReal lam), mul_comm (accel s f Φ b _)] using
        tailMass_mul_le_cost volume ham ctx.data_cont.measurable hp.1 hlam0.le)
  rw [← hjF lam] at hmass
  refine hmass.trans ((ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hrate) _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hlam0, ← ENNReal.ofReal_mul hD, mul_div_assoc,
    div_eq_mul_inv (lam ^ (-(323 / 81 : ℝ))), ← Real.rpow_neg_one, ← Real.rpow_add hlam0]
  congr 2
  ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
