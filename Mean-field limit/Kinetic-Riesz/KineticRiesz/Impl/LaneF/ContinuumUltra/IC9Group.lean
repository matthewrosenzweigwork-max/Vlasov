module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9FarTonelli
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Dyad
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC8

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric Filter KineticRiesz
open KineticRiesz.Impl.LaneK.X7gJoint KineticRiesz.Impl.LaneI.X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def nearKernel (R v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if v < R then v ^ (-3 : ℝ) else 0)

theorem measurable_nearKernel (R : ℝ) : Measurable (nearKernel R) :=
  ((measurable_id.pow_const _).ite (measurableSet_lt measurable_id measurable_const) measurable_const).ennreal_ofReal

/-- Relate a measurable full space-time representative to the actual pair trajectories on the
interval. The clamp is only outside the observed interval and never changes an integral. -/
theorem pair_representatives {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z₀ : Phase d) :
    ∃ m y : ℝ × Phase d → ℝ, Measurable m ∧ Measurable y ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z, m (t,z) = pairMin s b f Φ z₀ t z ∧ y (t,z) = sepNorm Φ z₀ t z := by
  let Y := fun q : ℝ × Phase d => Φ (pr b hb q.1) q.2
  let Y₀ := fun q : ℝ × Phase d => Y (q.1,z₀)
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hY : Continuous Y := continuous_charFlow_joint hr hb hf hΦ
  have hY₀ : Continuous Y₀ := hY.comp (continuous_fst.prodMk continuous_const)
  let m := fun q : ℝ × Phase d => min (accel s f Φ b q.2) ‖(Y q).2 - (Y₀ q).2‖
  let y := fun q : ℝ × Phase d => ‖(Y q).1 - (Y₀ q).1‖
  refine ⟨m, y, ( (measurable_accel hs0 hsd hb hf hΦ).comp measurable_snd).min
      ((hY.measurable.snd.sub hY₀.measurable.snd).norm),
    (hY.measurable.fst.sub hY₀.measurable.fst).norm, fun t ht z => ?_⟩
  simp only [m,y,Y,Y₀,pr_eq_self hb ht,pairMin,sepNorm, and_self]

theorem group_near_aeMeasurable {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hfm : Measurable f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (z₀ : Phase d) (W R : ℝ) :
    AEMeasurable (fun t => ∫⁻ z in bigGroup s b f Φ z₀ t W,
      ENNReal.ofReal (f₀ z) * nearKernel R (sepNorm Φ z₀ t z))
      (timeSlab b) := by
  obtain ⟨m,y,hm,hy,he⟩ := pair_representatives hs0 hsd hb hf hΦ z₀
  let A := {q | W ≤ m q ∧ m q < 2 * W}
  have hAm : MeasurableSet A := (measurableSet_le measurable_const hm).inter
    (measurableSet_lt hm measurable_const)
  let F := A.indicator (fun q => ENNReal.ofReal (f₀ q.2) * nearKernel R (y q))
  have hF : Measurable F := ((hfm.ennreal_ofReal.comp measurable_snd).mul
    ((measurable_nearKernel R).comp hy)).indicator hAm
  have hNF : Measurable (fun t => ∫⁻ z, F (t,z) ∂(volume : Measure (Phase d))) :=
    hF.lintegral_prod_right'
  refine hNF.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  have hG : MeasurableSet (bigGroup s b f Φ z₀ t W) := by
    convert hAm.preimage (measurable_const.prodMk measurable_id :
      Measurable fun z : Phase d => (t,z)) using 1
    ext z
    simp only [A, bigGroup, mem_preimage, mem_ofPred_eq, (he t ht' z).1]
  rw [← lintegral_indicator hG]
  refine lintegral_congr fun z => ?_
  have hAZ : (t,z) ∈ A ↔ z ∈ bigGroup s b f Φ z₀ t W := by
    simp only [A, bigGroup, mem_ofPred_eq, (he t ht' z).1]
  by_cases hz : z ∈ bigGroup s b f Φ z₀ t W
  · dsimp only [F]
    rw [indicator_of_mem (hAZ.2 hz), indicator_of_mem hz, (he t ht' z).2]
  · dsimp only [F]
    rw [indicator_of_notMem (fun hh => hz (hAZ.1 hh)), indicator_of_notMem hz]

/-- Near/far estimates combined and optimized at the stated radius for each high group. -/
theorem ic9_group_cost (hd : 4 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi)
    {D Λ W : ℝ} (hD : 0 ≤ D) (hW : 1 ≤ W) (hWΛ : W ≤ Λ) (z₀ : Phase d)
    (hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ)
    (hMass : labelWeight f₀ (tailSet (accel s f Φ b) W) ≤
      ENNReal.ofReal D * ENNReal.ofReal (W ^ (-(1 + 323 / 81 : ℝ)))) :
    ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t W,
      ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) ≤
      (ENNReal.ofReal T * IC9DensConstant d S *
          (∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce 2 y‖ₑ) + ENNReal.ofReal (40 * D)) *
        ENNReal.ofReal (Λ ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) * W ^ inversecubeGroupExp d (323 / 81)) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : s + 1 < (d : ℝ) := by linarith
  have hW0 : 0 < W := by linarith
  have hΛ0 : 0 < Λ := hW0.trans_le hWΛ
  set R := inversecubeRadius d (323 / 81) Λ W
  have hR : 0 < R := inversecube_radius_pos hΛ0 hW0 d
  let N := fun t => ∫⁻ z in bigGroup s b f Φ z₀ t W,
    ENNReal.ofReal (f₀ z) * nearKernel R (sepNorm Φ z₀ t z)
  let B := fun t => ∫⁻ z in bigGroup s b f Φ z₀ t W,
    ENNReal.ofReal (f₀ z) * farKernel R (sepNorm Φ z₀ t z)
  let K₂ := ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce 2 y‖ₑ
  let C := IC9DensConstant d S
  let nBound := C * ENNReal.ofReal (W ^ d) * (ENNReal.ofReal (R ^ ((d : ℝ) - 3)) * K₂)
  obtain ⟨m,y,hm,hy,he⟩ := pair_representatives hs0 hsd hb hf hΦ z₀
  have hGN (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : Measurable (fun z => pairMin s b f Φ z₀ t z) := by
    have ht' := Ioo_subset_Icc_self ht
    convert hm.comp (measurable_const.prodMk measurable_id :
      Measurable fun z : Phase d => (t,z)) using 1
    funext z
    exact (he t ht' z).1.symm
  have hGY (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : Measurable (sepNorm Φ z₀ t) := by
    have ht' := Ioo_subset_Icc_self ht
    convert hy.comp (measurable_const.prodMk measurable_id :
      Measurable fun z : Phase d => (t,z)) using 1
    funext z
    exact (he t ht' z).2.symm
  have hNear (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : N t ≤ nBound :=
    ic9_screened_near hs0 hsd hp hS hb hf hΦ ctx (Ioo_subset_Icc_self ht) z₀ hW
      ((measurableSet_le measurable_const (hGN t ht)).inter (measurableSet_lt (hGN t ht) measurable_const))
      (fun _ hz => hz.2) hR
  have hFar := ic9_group_far hs0 hsd ctx.data_cont.measurable hb hf hΦ hW0 hWΛ z₀ hΛ hR
  have hSplit : (∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t W,
      ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ))) =
      (∫⁻ t in Ioo (0 : ℝ) b, N t) + ∫⁻ t in Ioo (0 : ℝ) b, B t := by
    have hNm : AEMeasurable N (volume.restrict (Ioo (0 : ℝ) b)) :=
      group_near_aeMeasurable hs0 hsd ctx.data_cont.measurable hb hf hΦ z₀ W R
    rw [← lintegral_add_left' hNm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp_rw [kernel_near_add_far R, mul_add]
    have hm : Measurable (fun z => ENNReal.ofReal (f₀ z) * nearKernel R (sepNorm Φ z₀ t z)) :=
      (ctx.data_cont.measurable.ennreal_ofReal).mul ((measurable_nearKernel R).comp (hGY t ht))
    exact lintegral_add_left (μ := volume.restrict (bigGroup s b f Φ z₀ t W)) hm _
  have htN : (∫⁻ t in Ioo (0 : ℝ) b, N t) ≤ ENNReal.ofReal T * nBound := by
    calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) b, nBound := setLIntegral_mono' measurableSet_Ioo hNear
      _ = nBound * ENNReal.ofReal b := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbT) _
  have htF := hFar.trans (mul_le_mul_right hMass _)
  obtain ⟨hn, hf'⟩ := inversecube_radius_balance hd hΛ0 hW0 (β := (323 / 81 : ℝ))
  rw [hSplit]
  refine (add_le_add htN htF).trans_eq ?_
  have eNear : ENNReal.ofReal T * nBound = (ENNReal.ofReal T * C * K₂) *
      ENNReal.ofReal (Λ ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) * W ^ inversecubeGroupExp d (323 / 81)) := by
    unfold nBound
    rw [← hn, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have eFar : ENNReal.ofReal (40 * Λ / W ^ 2 * R ^ (-2 : ℝ)) *
      (ENNReal.ofReal D * ENNReal.ofReal (W ^ (-(1 + 323 / 81 : ℝ)))) =
      ENNReal.ofReal (40 * D) *
      ENNReal.ofReal (Λ ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) * W ^ inversecubeGroupExp d (323 / 81)) := by
    rw [← hf', ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hW0.le]
    simp only [Nat.cast_ofNat]
    rw [show 40 * Λ * W ^ (-(2 : ℝ)) * R ^ (-2 : ℝ) * (D * W ^ (-(1 + 323 / 81 : ℝ))) =
      (40 * D) * Λ * (W ^ (-(2 : ℝ)) * W ^ (-(1 + 323 / 81 : ℝ))) * R ^ (-2 : ℝ) by ring,
      ← Real.rpow_add hW0]
    dsimp only [R]
    ring
  rw [eNear, eFar, add_mul]

end KineticRiesz.Impl.LaneF.ContinuumUltra
