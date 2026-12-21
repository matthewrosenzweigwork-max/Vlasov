module
public import KineticRiesz.Pro.AngVolume
public import KineticRiesz.Pro.AngCutDer

/-! Angular cutoff. Uniform bounds for the omitted density and its derivative,
with the smaller bound outside the tube of radius the square root of the cutoff.
See the manuscript at eq:gridomit. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology
open LaneA.LemEst KineticRiesz.LaneF
open scoped NNReal ENNReal
variable {d q : ℕ}

theorem ang_omitted (hq : 2 * q ≤ d) {ε : ℝ} (hε : 0 < ε) {z : Phase d}
    (hz : 1 - angCut q hq ε z ≠ 0) : ∃ k, |angMom q hq k z| ≤ 2 * ε := by
  by_contra! h
  have ha : angCut q hq ε z = 1 := by
    refine Finset.prod_eq_one (fun k _ => psi_eq_one ?_)
    rw [le_div_iff₀ (by positivity : 0 < ε ^ 2)]
    have he := pow_le_pow_left₀ (by positivity) (h k).le 2
    rw [sq_abs] at he
    nlinarith [sq_nonneg ε]
  exact hz (by rw [ha, sub_self])

theorem ang_supp (hq : 2 * q ≤ d) {R ε : ℝ} (hε : 0 < ε) {U : Phase d → ℝ}
    (hU : ∀ z, U z ≠ 0 → ‖z‖ ≤ R) :
    tsupport (fun z => (1 - angCut q hq ε z) * U z) ⊆
      {z | ‖z‖ ≤ R ∧ ∃ k, |angMom q hq k z| ≤ 2 * ε} := by
  apply closure_minimal
  · intro z hz
    exact ⟨hU z (fun h => hz (by simp [h])), ang_omitted hq hε (fun h => hz (by simp [h]))⟩
  · rw [show {z : Phase d | ‖z‖ ≤ R ∧ ∃ k, |angMom q hq k z| ≤ 2 * ε} =
        {z : Phase d | ‖z‖ ≤ R} ∩ ⋃ k, {z | |angMom q hq k z| ≤ 2 * ε} by ext; simp]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iUnion_of_finite fun k =>
        isClosed_le (contDiff_angMom q hq k).continuous.abs continuous_const)

theorem ang_volume (hq : 2 * q ≤ d) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {x : Pos d} (hx : ∀ k, Real.sqrt ε ≤ ‖pvec hq k x‖) :
    volume.real {v : Pos d | ‖v‖ ≤ R ∧ ∃ k, |angMom q hq k (x,v)| ≤ 2 * ε} ≤
      (q * (4 * (2 * R) ^ (d - 1))) * Real.sqrt ε := by
  have hsub : {v : Pos d | ‖v‖ ≤ R ∧ ∃ k, |angMom q hq k (x,v)| ≤ 2 * ε} ⊆
      ⋃ k : Fin q, {v : Pos d | ‖v‖ ≤ R ∧ |angMom q hq k (x,v)| ≤ 2 * ε} := by
    rintro v ⟨hv,k,hk⟩
    exact mem_iUnion.mpr ⟨k,hv,hk⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans
    ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun k _ => ang_volume_one hq k hR hε (hx k))).trans_eq ?_)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (q : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg q), ENNReal.ofReal_natCast]

theorem ang_strip {d q : ℕ} (hq : 2 * q ≤ d) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ U : Phase d → ℝ,
      ContDiff ℝ 1 U → (∀ z, U z ≠ 0 → ‖z‖ ≤ R) → (∀ z, |U z| ≤ M) →
      (∀ z, ε * ‖fderiv ℝ U z‖ ≤ 1) →
      let w := spatialDensity (fun z => (1 - angCut q hq ε z) * U z)
      ∀ x : Pos d, |w x| + ε * ‖fderiv ℝ w x‖ ≤ C ∧
        ((∀ k : Fin q, Real.sqrt ε ≤ ‖pvec hq k x‖) →
          |w x| + ε * ‖fderiv ℝ w x‖ ≤ C * Real.sqrt ε) := by
  obtain ⟨K, hK, hder⟩ := ang_der hq R
  let A := M + 1 + M * K
  let B := max (volume.real (closedBall (0 : Pos d) R)) (q * (4 * (2 * R) ^ (d - 1)))
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := le_max_of_le_left measureReal_nonneg
  refine ⟨A * B, mul_nonneg ha hb, fun ε hε _ U hc hs hu hd x => ?_⟩
  let f := fun z => (1 - angCut q hq ε z) * U z
  let S := fun x : Pos d => {v : Pos d | ‖v‖ ≤ R ∧ ∃ k, |angMom q hq k (x,v)| ≤ 2 * ε}
  have hS : ∀ x, MeasurableSet (S x) := by
    intro y
    have h : S y = {v | ‖v‖ ≤ R} ∩ ⋃ k, {v | |angMom q hq k (y,v)| ≤ 2 * ε} := by
      ext; simp [S]
    rw [h]
    exact IsClosed.measurableSet ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_iUnion_of_finite fun k => isClosed_le ((contDiff_angMom q hq k).continuous.comp
        (continuous_const.prodMk continuous_id)).abs continuous_const))
  have hb' : ∀ y, S y ⊆ closedBall 0 R := fun _ _ h => mem_closedBall_zero_iff.mpr h.1
  have hv : ∀ y, volume (S y) ≠ ⊤ := fun y =>
    (lt_of_le_of_lt (measure_mono (hb' y)) measure_closedBall_lt_top).ne
  have hsub : ∀ x v, (x, v) ∈ tsupport f → v ∈ S x := by
    intro y v h
    have h' := ang_supp hq hε hs h
    exact ⟨(norm_snd_le (y,v)).trans h'.1, h'.2⟩
  have hf : ContDiff ℝ 1 f :=
    (contDiff_const.sub ((contDiff_angCut q hq ε).of_le (by simp))).mul hc
  have hR' : ∀ z, f z ≠ 0 → ‖z‖ ≤ R := fun z hz => hs z (fun h => hz (by simp [f,h]))
  have hang : ∀ z, |1 - angCut q hq ε z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (sub_nonneg.mpr (angCut_le_one q hq ε z))]
    exact sub_le_self _ (angCut_nonneg q hq ε z)
  have hF : ∀ z, |f z| ≤ M := by
    intro z
    unfold f; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hang z)).trans (hu z)
  have hD : ∀ z, ‖fderiv ℝ f z‖ ≤ (1 + M * K) / ε := by
    intro z
    have hP : HasFDerivAt f _ z :=
      (((contDiff_angCut q hq ε).differentiable (by simp) z).hasFDerivAt.const_sub 1).mul
        (hc.differentiable one_ne_zero z).hasFDerivAt
    rw [hP.fderiv, add_div, mul_div_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hang z)).trans
        ((le_div_iff₀ hε).mpr (by rw [mul_comm]; exact hd z))
    · rw [norm_smul, Real.norm_eq_abs, norm_neg]
      by_cases hz : U z = 0
      · rw [hz, abs_zero, zero_mul]; positivity
      exact mul_le_mul (hu z) (hder ε hε z (hs z hz)) (norm_nonneg _) hM
  have h1 := abs_spatialDensity_le hF hS hv (fun y v h => hsub y v (subset_tsupport f h)) x
  have h2 := norm_fderiv_spatialDensity_le hf hR' hD hF hS hv hsub x
  have h3 := (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hε.le)).trans_eq
    (show M * volume.real (S x) + ε * ((1 + M * K) / ε * volume.real (S x)) = A * volume.real (S x) by
      unfold A; field_simp; ring)
  constructor
  · exact h3.trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_left (measureReal_mono (hb' x) measure_closedBall_lt_top.ne)) ha)
  · intro hx
    rw [mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left ((ang_volume hq hR hε hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))) ha)

#print axioms ang_strip
end KineticRiesz.Impl.LaneE.C4
