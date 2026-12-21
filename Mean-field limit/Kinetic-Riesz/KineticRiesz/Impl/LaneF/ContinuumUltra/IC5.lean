module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICCellRoot

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set KineticRiesz
open KineticRiesz.Impl.LaneI KineticRiesz.Impl.IntFlow
open X7gIC5
open scoped ENNReal NNReal

/-- Exact IC.5 statement of record (v2), summed over disjoint initial velocity floor cells. -/
theorem label_serre_bound : (∀ {d : ℕ} {s : ℝ} (_hs0 : 0 < s) (_hsd : s + 1 < d) (S : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (_hf0 : ∀ z, 0 ≤ f₀ z) (_hc₀ : HasCompactSupport f₀)
      (_hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S) {b : ℝ} (_hb : 0 < b)
      {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (_hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
      {Yi : ℝ → Phase d → Phase d}
      (_hYi : ∀ t ∈ Set.Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
      {lam : ℝ} (_hlam : 1 ≤ lam),
      (∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity
          (labelDensity (tailSet (accel s f Φ b) lam) f₀ Yi 0 p.1) p.2) ^ (((d : ℝ) + 3) / d)) ^
          ((d : ℝ) / ((d : ℝ) + 3)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (lam ^ (-(1 : ℝ) / ((d : ℝ) + 3))) *
          (∫⁻ z in tailSet (accel s f Φ b) lam, ENNReal.ofReal (accel s f Φ b z * f₀ z)) ^
            (((d : ℝ) + 1) / ((d : ℝ) + 3))) := by
  intro d s hs0 hsd S
  have hd0 : (0 : ℝ) < d := by linarith
  have hd : 1 ≤ d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  set p := ((d : ℝ) + 3) / (d : ℝ)
  set r := (d : ℝ) / ((d : ℝ) + 3)
  set α : ℝ := 2 / ((d : ℝ) + 3)
  set β : ℝ := ((d : ℝ) + 1) / ((d : ℝ) + 3)
  have hp : 1 ≤ p := (le_div_iff₀ hd0).2 (by linarith)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hrp : r = 1 / p := by unfold r p; field_simp
  have hα : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hβ : β = 1 - α := by unfold β α; field_simp; ring
  have hβ0 : 0 ≤ β := by positivity
  obtain ⟨C, hC, hcell⟩ := cellMoment_le hd (Real.sqrt_nonneg (d : ℝ))
  refine ⟨C ^ r * max S 0 ^ α, ?_⟩
  intro f₀ hn hc hS b hb f hf Φ hΦ Yi hYi lam hlam
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hrange : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf0c : Continuous f₀ := by
    have h := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  obtain ⟨Yc, R, B, hYcc, hYYc, hR, hB, hRC⟩ := X7gIC5Push.label_data hrange hn hc hb hf hΦ hYi
  have hInv : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yc t (Φ t z) = z) ∧ ∀ w, Φ t (Yc t w) = w := by
    intro t ht
    rw [← funext (hYYc t ht)]
    exact hYi t ht
  let A := tailSet (accel s f Φ b) lam
  have ham := measurable_accel hs0 hsd hb hf hΦ
  have hA : MeasurableSet A := measurableSet_le measurable_const ham
  obtain ⟨F, hF⟩ := floorIdx_finite_on_nonzero hc
  set J := fun ν => phaseCost (s := s) (b := b) f₀ f Φ (floorCell A ν)
  set Jtot := phaseCost (s := s) (b := b) f₀ f Φ A
  have hJtot : (∑ ν ∈ F, J ν) = Jtot := floorCost_sum hA hf0c.measurable ham hF
  let U := Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d))
  let D := fun ν (q : ℝ × Pos d) => labelDensityE (floorCell A ν) f₀ Yc q.1 q.2
  let D₀ := fun q : ℝ × Pos d => labelDensityE A f₀ Yc q.1 q.2
  have hD (ν : Fin d → ℤ) : Measurable (D ν) :=
    measurable_labelDensityE (measurableSet_floorCell hA ν) hf0c.measurable hYcc.measurable
  have hsum (q : ℝ × Pos d) : D₀ q = ∑ ν ∈ F, D ν q :=
    labelDensityE_floor_sum hA hf0c.measurable
      (hYcc.measurable.comp (measurable_const.prodMk measurable_id)) hF q.2
  have hI := accel_weight_integrable hs0 hsd hc hb hf hΦ
  set K := ENNReal.ofReal (C ^ r) * ENNReal.ofReal (lam ^ (-1 / ((d : ℝ) + 3)))
  have hncell (ν : Fin d → ℤ) :
      (∫⁻ q in U, (D ν q) ^ p) ^ r ≤ K * (labelSlabSup f₀ ν ^ α * J ν ^ β) := by
    let νc : Pos d := WithLp.toLp 2 (fun i => (ν i : ℝ))
    let Bν := (labelSlabSup f₀ ν).toReal
    let Iν := ∫ z in floorCell A ν, f₀ z * accel s f Φ b z
    have hBν : 0 ≤ Bν := ENNReal.toReal_nonneg
    have hBν' := velocity_cell_no_B hS ν
    have hJν : 0 ≤ Iν := integral_nonneg fun z => mul_nonneg (hn z)
      (X7gIC9b.accel_nonneg hb.le f Φ z)
    have hH := measurableSet_floorCell hA ν
    have hData : ∀ z ∈ floorCell A ν, lam ≤ accel s f Φ b z ∧
        ‖z.2 - νc‖ ≤ Real.sqrt d ∧ f₀ z ≤ Bν := by
      intro z hz
      have hv : floorIdx z = ν := hz.2
      refine ⟨hz.1, ?_, le_labelSlabSup hBν' ?_⟩
      · simpa only [hv, νc] using norm_sub_floorCenter_le z
      · simpa only [hv] using mem_slab_floor z
    have hpre := hcell hs0 hsd hn hc hb hf hΦ hInv hH νc hlam hBν hData hI.integrableOn
    have hgal := galilean_moment_eq hs0 hsd hn hc hb hf hΦ hYcc hInv hH νc hp0
    have hBνE : ENNReal.ofReal Bν = labelSlabSup f₀ ν := ENNReal.ofReal_toReal hBν'
    have hJνE : ENNReal.ofReal Iν = J ν := moment_ofReal_cell hn hb hI.integrableOn
    rw [show (∫⁻ q in U, D ν q ^ p) = ∫⁻ q in U, ENNReal.ofReal
        (spatialDensity (labelDensity (floorCell A ν) f₀ Yc νc q.1) q.2 ^ p) from hgal]
    simpa only [K, α, β, hBνE, hJνE] using root_cell_bound hd hC hBν hJν hlam0 hpre
  have hSum : (∫⁻ q in U, D₀ q ^ p) ^ r ≤
      K * ((ENNReal.ofReal S) ^ α * Jtot ^ β) := by
    rw [hrp]
    simp_rw [hsum]
    refine (finite_moment_minkowski hD hp).trans ?_
    simp_rw [← hrp]
    calc _ ≤ ∑ ν ∈ F, K * (labelSlabSup f₀ ν ^ α * J ν ^ β) :=
          Finset.sum_le_sum fun ν _ => hncell ν
      _ = K * ∑ ν ∈ F, labelSlabSup f₀ ν ^ α * J ν ^ β := (Finset.mul_sum _ _ _).symm
      _ ≤ K * ((ENNReal.ofReal S) ^ α * Jtot ^ β) := by
        have hS' : ∑ ν ∈ F, labelSlabSup f₀ ν ≤ ENNReal.ofReal S :=
          (ENNReal.sum_le_tsum F).trans hS
        have hHol := finite_cell_holder (B := labelSlabSup f₀) (J := J) F hα hα1
        rw [← hβ, hJtot] at hHol
        exact mul_le_mul' le_rfl (hHol.trans (mul_le_mul' (ENNReal.rpow_le_rpow hS' hα) le_rfl))
  have hg : (∫⁻ q in U, D₀ q ^ p) =
      ∫⁻ q in U, ENNReal.ofReal (spatialDensity (labelDensity A f₀ Yi 0 q.1) q.2) ^ p := by
    rw [galilean_moment_eq hs0 hsd hn hc hb hf hΦ hYcc hInv hA 0 hp0]
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq => ?_
    have hq' := Ioo_subset_Icc_self hq.1
    rw [X7gIC5Int.labelDensity_congr A 0 (fun w => (hYYc q.1 hq' w).symm)]
    exact (ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun v => indicator_nonneg (fun z _ => hn z) _) hp0).symm
  rw [hg] at hSum
  have hS0 : ENNReal.ofReal (max S 0) = ENNReal.ofReal S := by
    by_cases hS0 : 0 ≤ S
    · rw [max_eq_left hS0]
    · rw [max_eq_right (le_of_not_ge hS0), ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (le_of_not_ge hS0)]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC _), ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hα, hS0]
  have hJconv : (∫⁻ z in A, ENNReal.ofReal (accel s f Φ b z * f₀ z)) = Jtot := by
    exact lintegral_congr fun z => by rw [mul_comm]
  change _ ≤ _ * _ * (∫⁻ z in A, _) ^ β
  rw [hJconv]
  exact hSum.trans_eq (by unfold K; ac_rfl)

end KineticRiesz.Impl.LaneF.ContinuumUltra
