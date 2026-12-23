module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughForce
public import KineticRiesz.Impl.LaneE.X5cBootAux

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Topology Metric Filter
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

noncomputable def slabHeight (g : Phase d → ℝ) : ℝ≥0∞ :=
  ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)

noncomputable def slabVolumeConst (g : Phase d → ℝ) (c : ℝ) : ℝ :=
  c * (slabHeight g).toReal * (Real.sqrt (d : ℝ)) ^ d *
    volume.real (closedBall (0 : Pos d) 1)

/-- Entire dimensional polynomial for the velocity-neighbourhood volume. -/
theorem densPConst_eq_pow {g : Phase d → ℝ} (_hS : slabHeight g < ⊤)
    {c P : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) :
    (densPConst g c P : ℝ) = slabVolumeConst g c * (1 + P) ^ d := by
  have hsum : (∑ _ : Fin d, (P + 1) ^ 2) = (d : ℝ) * (1 + P) ^ 2 := by simp [add_comm]
  have hroot : Real.sqrt (∑ _ : Fin d, (P + 1) ^ 2) = Real.sqrt (d : ℝ) * (1 + P) := by
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  have eh : (densPConst g c P : ℝ) = (densPConstE g c P).toReal := by
    unfold densPConst
    rfl
  rw [eh, densPConstE, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    hroot, ← measureReal_def, Measure.addHaar_real_closedBall' _ _ (by positivity),
    finrank_euclideanSpace_fin, mul_pow, slabVolumeConst, slabHeight]
  ring

/-- Optimizing the radial force split in the logarithmic case gives linear growth in
the maximal velocity increment. No log moment of the datum is required. -/
theorem log_force_le_linear (hd : 2 ≤ d) {ρ : Measure (Pos d)} {R : ℝ≥0}
    {A P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hR : (R : ℝ) ≤ A * (1 + P) ^ d)
    (hρ : ρ ≤ (R : ℝ≥0∞) • volume) (hM : ρ univ ≤ (1 : ℝ≥0)) (x : Pos d) :
    ‖rieszField 0 ρ x‖ ≤ (A * ballConst d / ((d : ℝ) - 1) + 1) * (1 + P) := by
  have hds : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hK0 := ballConst_nonneg d
  let X := 1 + P
  have hX : 0 < X := by dsimp [X]; linarith
  let δ := X⁻¹ / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδe : 3 * δ = X⁻¹ := by dsimp [δ]; ring
  have hp : X ^ d * (X⁻¹) ^ ((d : ℝ) - 1) = X := by
    rw [← Real.rpow_natCast, Real.inv_rpow hX.le, ← Real.rpow_neg hX.le,
      ← Real.rpow_add hX]
    rw [show (d : ℝ) + -((d : ℝ) - 1) = 1 by ring, Real.rpow_one]
  have hi : (X⁻¹) ^ (-(1 : ℝ)) = X := by
    rw [Real.rpow_neg (inv_nonneg.2 hX.le), Real.rpow_one, inv_inv]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine (force_integral_split (by omega : 1 ≤ d) (s := 0) le_rfl (by linarith) hδ hρ hM x).trans ?_
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_add, NNReal.coe_one, mul_one, hδe, hi]
  calc
    _ ≤ (A * X ^ d) * (ballConst d * ((X⁻¹) ^ ((d : ℝ) - 1) / ((d : ℝ) - 1))) + X :=
      add_le_add (mul_le_mul_of_nonneg_right hR (by positivity)) le_rfl
    _ = _ := by
      calc
        _ = (A * ballConst d / ((d : ℝ) - 1)) * (X ^ d * (X⁻¹) ^ ((d : ℝ) - 1)) + X := by ring
        _ = _ := by rw [hp]; ring

noncomputable def velSup (Φ : ℝ → Phase d → Phase d) (t : ℝ) : ℝ :=
  ⨆ z, ‖(Φ t z).2 - z.2‖

/-- On a smooth interval the velocity increment over all labels is finite and continuous,
even though the supremum is over all of phase space. -/
theorem velSup_props {s T : ℝ} (hT : 0 ≤ T) {f : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f T Φ) {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity f Φ t).map Prod.fst) x‖ ≤ B) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ velSup Φ t) ∧
      ContinuousOn (velSup Φ) (Icc 0 T) ∧ velSup Φ 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ velSup Φ t := by
  have hbdd : ∀ t ∈ Icc (0 : ℝ) T, BddAbove (range fun z => ‖(Φ t z).2 - z.2‖) :=
    fun t ht => ⟨(B : ℝ) * t, by rintro _ ⟨z,rfl⟩; exact X5c.snd_sub_self_le h hB z ht⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ velSup Φ t :=
    fun t ht z => le_ciSup (hbdd t ht) z
  refine ⟨hle, ?_, ?_, fun t ht => (norm_nonneg _).trans (hle t ht 0)⟩
  · have hLip : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
        a ≤ b → |velSup Φ b - velSup Φ a| ≤ B * (b - a) := by
      intro a ha b hb hab
      rw [abs_le]
      constructor
      · have hh : velSup Φ a ≤ velSup Φ b + B * (b - a) := by
          apply ciSup_le
          intro z
          have hv := X5c.snd_sub_le h hB z ha.1 hab hb.2
          change ‖(Φ a z).2 - z.2‖ ≤ velSup Φ b + (B : ℝ) * (b - a)
          have hh := norm_le_norm_add_norm_sub' ((Φ a z).2 - z.2) ((Φ b z).2 - z.2)
          rw [sub_sub_sub_cancel_right, norm_sub_rev ((Φ a z).2) ((Φ b z).2)] at hh
          exact hh.trans (add_le_add (hle b hb z) hv)
        linarith
      · have hh : velSup Φ b ≤ velSup Φ a + B * (b - a) := by
          apply ciSup_le
          intro z
          have hv := X5c.snd_sub_le h hB z ha.1 hab hb.2
          change ‖(Φ b z).2 - z.2‖ ≤ velSup Φ a + (B : ℝ) * (b - a)
          have hh := norm_le_norm_add_norm_sub' ((Φ b z).2 - z.2) ((Φ a z).2 - z.2)
          rw [sub_sub_sub_cancel_right] at hh
          exact hh.trans (add_le_add (hle a ha z) hv)
        linarith
    have hL : LipschitzOnWith B (velSup Φ) (Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (velSup Φ a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab)]
        exact hLip a ha b hb hab
      · rw [abs_of_nonneg (sub_nonneg.2 hba)]
        exact hLip b hb a ha hba
    exact hL.continuousOn
  · simp [velSup, fun z => KineticRiesz.Impl.IntFlow.flow_zero h.field_integrable h.flow_eq z hT]

/-- Uniform-in-data logarithmic velocity bound when the approximating data lie below
one slab envelope; this is the s=0 counterpart of the positive-power results. -/
theorem log_vel_bound (hd : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T) {μ g : Phase d → ℝ}
    (hprob : IsProbDensity μ) (hμm : Measurable μ) {c : ℝ} (hc : 0 ≤ c) (hμg : ∀ z, μ z ≤ c * g z)
    (hS : slabHeight g < ⊤) {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol 0 μ T Φ) {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField 0 ((pushDensity μ Φ t).map Prod.fst))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(Φ t z).2 - z.2‖ ≤ Real.exp ((slabVolumeConst g c * ballConst d / ((d : ℝ) - 1) + 1) * T) - 1 := by
  have hd1 : 1 ≤ d := by omega
  have hds : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hK0 := ballConst_nonneg d
  have hA : 0 ≤ slabVolumeConst g c := by unfold slabVolumeConst; positivity
  let K := slabVolumeConst g c * ballConst d / ((d : ℝ) - 1) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨R,hR⟩ := h.density_bound
  have hB := field_bound_sol hd1 (s := 0) le_rfl (by linarith) h (X5c.mass_le_one hprob) hR
  obtain ⟨hvel,hPc,_,hP⟩ := velSup_props hT h hB
  have hfB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖rieszField 0 ((pushDensity μ Φ t).map Prod.fst) x‖ ≤ K * (1 + velSup Φ t) := by
    intro t ht x
    have hmap := X5c.map_fst_le_densP_gen h hLip hB hc hS hμm hμg ht (hvel t ht)
    have hmass : ((pushDensity μ Φ t).map Prod.fst) univ ≤ (1 : ℝ≥0) := by
      have hm : Measurable (fun z => (Φ t z).1) :=
        measurable_fst.comp (rieszCharSol_continuous_slice h ht).measurable
      rw [pushDensity_map_fst μ (rieszCharSol_continuous_slice h ht).measurable,
        Measure.map_apply hm MeasurableSet.univ, preimage_univ]
      exact X5c.mass_le_one hprob
    exact log_force_le_linear hd hA (hP t ht) (densPConst_eq_pow hS hc (hP t ht)).le hmap hmass x
  have hRc : ContinuousOn (fun t => 1 + velSup Φ t) (Icc (0 : ℝ) T) := continuousOn_const.add hPc
  have hle : ∀ t ∈ Icc (0 : ℝ) T, 1 + velSup Φ t ≤ 1 + K * ∫ u in (0 : ℝ)..t, (1 + velSup Φ u) := by
    intro t ht
    rw [add_le_add_iff_left, ← intervalIntegral.integral_const_mul]
    apply ciSup_le
    intro z
    rw [KineticRiesz.Impl.IntFlow.eq_snd h.field_integrable h.flow_eq z ht, add_sub_cancel_left]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ (fun u hu => ?_)) ?_
    · exact hfB u ⟨hu.1.le,hu.2.trans ht.2⟩ _
    · exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        exact (continuousOn_const.mul hRc).mono (Icc_subset_Icc_right ht.2))
  have hgr := KineticRiesz.Impl.IntFlow.integral_gronwall hK hT hRc hle
  intro t ht z
  have hex := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK)
  have hv := hvel t ht z
  linarith [hgr t ht]

end KineticRiesz.Impl.LaneF.ContinuumUltra
