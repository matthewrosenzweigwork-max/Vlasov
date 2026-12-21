module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICCells
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICCellMoment
public import KineticRiesz.Impl.LaneK.X7gJoint

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric Filter KineticRiesz
open KineticRiesz.Impl.LaneI KineticRiesz.Impl.LaneK.X7gJoint
open X7gIC5 KineticRiesz.Impl.LaneK.X7gGP5a
open scoped ENNReal NNReal

variable {d : ℕ}

theorem measurable_accel {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) : Measurable (accel s f Φ b) := by
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  let Kf : ℝ × Pos d → Pos d := fun p => rieszFieldSmooth s (f (pr b hb p.1)) p.2
  let X : ℝ × Phase d → Pos d := fun p => (Φ (pr b hb p.1) p.2).1
  let G : ℝ × Phase d → ℝ := fun p => ‖Kf (p.1, X p)‖
  have hKf : Continuous Kf := continuous_field_pr hs0 hsd hb hf
  have hY : Continuous (fun p : ℝ × Phase d => Φ (pr b hb p.1) p.2) :=
    continuous_charFlow_joint hr hb hf hΦ
  have hX : Continuous X := continuous_fst.comp hY
  have hMapG : Continuous (fun p : ℝ × Phase d => (p.1, X p)) := continuous_fst.prodMk hX
  have hG : Continuous G := (hKf.comp hMapG).norm
  have he : accel s f Φ b = fun z => ∫ t in Ioc (0 : ℝ) b, G (t, z) := by
    funext z
    rw [accel, intervalIntegral.integral_of_le hb.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp [G, Kf, X, pr_eq_self hb ⟨ht.1.le, ht.2⟩]
  rw [he]
  exact (hG.measurable.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0 : ℝ) b))).measurable

theorem accel_weight_integrable {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    Integrable (fun z => f₀ z * accel s f Φ b z) := by
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf0c : Continuous f₀ := by
    have h := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  obtain ⟨M, hM⟩ := X7gIC9b.accel_bdd hr hb.le hf Φ
  have hmass : Integrable f₀ (volume : Measure (Phase d)) := hf0c.integrable_of_hasCompactSupport hc
  have hI := hmass.norm.const_mul (max M 0)
  refine hI.mono' (hf0c.measurable.mul (measurable_accel hs0 hsd hb hf hΦ)).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    have ha : 0 ≤ accel s f Φ b z := X7gIC9b.accel_nonneg hb.le f Φ z
    have hab : accel s f Φ b z ≤ max M 0 := by linarith [hM z, le_max_left M 0]
    rw [norm_mul, Real.norm_eq_abs (accel s f Φ b z), abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans_eq (mul_comm _ _)

@[expose] def phaseCost {s : ℝ} {b : ℝ} (f₀ : Phase d → ℝ) (f : ℝ → Phase d → ℝ)
    (Φ : ℝ → Phase d → Phase d) (A : Set (Phase d)) : ℝ≥0∞ :=
  ∫⁻ z in A, ENNReal.ofReal (f₀ z * accel s f Φ b z)

theorem moment_ofReal_cell {s : ℝ} {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {A : Set (Phase d)} (hI : IntegrableOn (fun z => f₀ z * accel s f Φ b z) A) :
    ENNReal.ofReal (∫ z in A, f₀ z * accel s f Φ b z) = phaseCost (s := s) (b := b) f₀ f Φ A :=
  ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun z => mul_nonneg (hn z) (X7gIC9b.accel_nonneg hb.le f Φ z))

theorem floorCost_sum {s : ℝ} {b : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {A : Set (Phase d)}
    (hA : MeasurableSet A) (hfm : Measurable f₀) (ham : Measurable (accel s f Φ b))
    {F : Finset (Fin d → ℤ)} (hF : ∀ z, f₀ z ≠ 0 → floorIdx z ∈ F) :
    ∑ ν ∈ F, phaseCost (s := s) (b := b) f₀ f Φ (floorCell A ν) =
      phaseCost (s := s) (b := b) f₀ f Φ A := by
  classical
  let G := fun z => ENNReal.ofReal (f₀ z * accel s f Φ b z)
  have hG : Measurable G := (hfm.mul ham).ennreal_ofReal
  unfold phaseCost
  change (∑ ν ∈ F, ∫⁻ z in floorCell A ν, G z) = ∫⁻ z in A, G z
  simp_rw [← lintegral_indicator (measurableSet_floorCell hA _)]
  rw [← lintegral_finsetSum _ (fun ν _ => hG.indicator (measurableSet_floorCell hA ν)),
    ← lintegral_indicator hA]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    by_cases hz0 : f₀ z = 0
    · rw [show G z = 0 by simp [G, hz0]]
      exact Finset.sum_eq_zero fun ν _ => by
        by_cases hv : z ∈ floorCell A ν <;> simp [hv, G, hz0]
    · rw [Finset.sum_eq_single (floorIdx z)]
      · rw [indicator_of_mem (show z ∈ floorCell A (floorIdx z) from ⟨hz,rfl⟩)]
      · intro ν hν hne
        exact indicator_of_notMem (show z ∉ floorCell A ν from fun h => hne h.2.symm) _
      · exact fun h => False.elim (h (hF z hz0))
  · rw [indicator_of_notMem hz]
    exact Finset.sum_eq_zero fun ν _ =>
      indicator_of_notMem (show z ∉ floorCell A ν from fun h => hz h.1) _

theorem labelDensityE_floor_sum {A : Set (Phase d)} (hA : MeasurableSet A)
    {f₀ : Phase d → ℝ} (hfm : Measurable f₀) {Yi : ℝ → Phase d → Phase d} {t : ℝ}
    (hYi : Measurable (Yi t)) {F : Finset (Fin d → ℤ)}
    (hF : ∀ z, f₀ z ≠ 0 → floorIdx z ∈ F) (x : Pos d) :
    labelDensityE A f₀ Yi t x = ∑ ν ∈ F, labelDensityE (floorCell A ν) f₀ Yi t x := by
  unfold labelDensityE
  have hm (ν : Fin d → ℤ) :
      Measurable (fun v : Pos d => ENNReal.ofReal ((floorCell A ν).indicator f₀ (Yi t (x,v)))) :=
    ((hfm.indicator (measurableSet_floorCell hA ν)).ennreal_ofReal.comp hYi).comp measurable_prodMk_left
  rw [← lintegral_finsetSum F fun ν _ => hm ν]
  exact lintegral_congr fun v => indicator_floor_sum hF (Yi t (x, v))

/-- Both velocity and position translations undo the Galilean change with no volume factor.
This is the density formula before taking the spacetime (L^p) seminorm. -/
theorem galilean_density_eq {A : Set (Phase d)} {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z)
    {Yi : ℝ → Phase d → Phase d} {ν : Pos d} {t : ℝ} {x : Pos d}
    (hi : Integrable (fun v => labelDensity A f₀ Yi ν t (x, v))) :
    ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi ν t) x) =
      labelDensityE A f₀ Yi t (x + t • ν) := by
  rw [spatialDensity, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun v => indicator_nonneg (fun z _ => hn z) (Yi t (galShift ν t (x, v))))]
  unfold labelDensity labelDensityE galShift
  exact lintegral_add_right_eq_self (μ := (volume : Measure (Pos d)))
    (fun v : Pos d => ENNReal.ofReal (A.indicator f₀ (Yi t (x + t • ν,v)))) ν

@[expose] noncomputable def labelSlabSup (f₀ : Phase d → ℝ) (ν : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)

theorem le_labelSlabSup {f₀ : Phase d → ℝ} {ν : Fin d → ℤ} (hfin : labelSlabSup f₀ ν ≠ ⊤)
    {z : Phase d} (hz : z ∈ velocitySlab ν) : f₀ z ≤ (labelSlabSup f₀ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (le_iSup₂ (f := fun z (_ : z ∈ velocitySlab ν) => ENNReal.ofReal (f₀ z)) z hz)

theorem velocity_cell_no_B {d : ℕ} {f₀ : Phase d → ℝ} {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    (ν : Fin d → ℤ) :
    labelSlabSup f₀ ν ≠ ⊤ :=
  ((ENNReal.le_tsum (f := labelSlabSup f₀) ν).trans hS).trans_lt ENNReal.ofReal_lt_top |>.ne

end KineticRiesz.Impl.LaneF.ContinuumUltra
