module

public import KineticRiesz.LaneG.FailureLaw

/-!
# th:failure, sub-chain (v), node Fv5a: the abstract eq:time bound for the law eq:two

Source l.5777-5806 (eq:two, eq:time): for a test `φ` with values in `[0,1]` and `φ + φ ∘ S ≤ 1`,
on each trajectory the average over the two branches and the label permutation is at most
`1/2 + (Lip φ / 2) · N⁻¹ Σ_i |x_i(T+h) - x_i(T-h)|`.

Here the dynamics enter only through a time-one map `Ψ` that commutes with relabelling. The upper
bounds need only a.e.-measurability of the two branch maps (not of `Ψ` or of the test): the lower
Lebesgue integral is superadditive and `lintegral_map_le` holds for every integrand.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG
open scoped ENNReal

variable {d N : ℕ}

/-- Superadditivity of the lower integral over a finite sum (no measurability). -/
theorem sum_lintegral_le_lintegral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    calc ∫⁻ a, f j a ∂μ + ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, f j a ∂μ + ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
          gcongr
      _ ≤ ∫⁻ a, (f j a + ∑ i ∈ s, f i a) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ a, ∑ i ∈ insert j s, f i a ∂μ := by
          congr 1; funext a; rw [Finset.sum_insert hj]

/-- The sum of `g (σ i)` over all permutations does not depend on `i`. -/
theorem sum_perm_apply_eq {M : Type*} [AddCommMonoid M] (g : Fin N → M) (i i' : Fin N) :
    ∑ σ : Equiv.Perm (Fin N), g (σ i) = ∑ σ : Equiv.Perm (Fin N), g (σ i') := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i' i)) _ _ fun σ => ?_
  simp [Equiv.Perm.mul_apply]

/-- `N · Σ_σ g (σ i) = N! · Σ_j g j`. -/
theorem card_mul_sum_perm_apply {M : Type*} [AddCommMonoid M] (g : Fin N → M) (i : Fin N) :
    N • ∑ σ : Equiv.Perm (Fin N), g (σ i) =
      Fintype.card (Equiv.Perm (Fin N)) • ∑ j, g j := by
  have h1 : ∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), g (σ i') =
      ∑ _i' : Fin N, ∑ σ : Equiv.Perm (Fin N), g (σ i) :=
    Finset.sum_congr rfl fun i' _ => (sum_perm_apply_eq g i i').symm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [← h1, Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, g (σ i') = ∑ j, g j := fun σ =>
    Equiv.sum_comp σ g
  rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_const, Finset.card_univ]

/-- Averaging over permutations: `(N!)⁻¹ Σ_σ g (σ i) = N⁻¹ Σ_j g j` in `ℝ≥0∞`. -/
theorem perm_avg_eq (hN : 0 < N) (g : Fin N → ℝ≥0∞) (i : Fin N) :
    ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) * ∑ σ : Equiv.Perm (Fin N), g (σ i) =
      (N : ℝ≥0∞)⁻¹ * ∑ j, g j := by
  have h := card_mul_sum_perm_apply g i
  simp only [nsmul_eq_mul] at h
  have hc0 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  calc ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) * ∑ σ : Equiv.Perm (Fin N), g (σ i)
      = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
          ((N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin N), g (σ i))) := by
        rw [← mul_assoc ((N : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
    _ = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
          ((N : ℝ≥0∞)⁻¹ * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) * ∑ j, g j)) := by rw [h]
    _ = (N : ℝ≥0∞)⁻¹ * ∑ j, g j := by
        rw [mul_left_comm, ← mul_assoc ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹),
          ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

/-- Lower integral of a label-`i` observable of a time-one map `Ψ` that commutes with relabelling,
under the law eq:two: at most the branch-and-label average under `μ`. -/
theorem lintegral_eqTwoLaw_le (hN : 0 < N) (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    {Φm Φp : Config d N → Config d N} (hΦm : AEMeasurable Φm μ) (hΦp : AEMeasurable Φp μ)
    (Ψ : Config d N → Config d N)
    (hΨ : ∀ Z (σ : Equiv.Perm (Fin N)), Ψ (Z ∘ σ) = Ψ Z ∘ σ) (f : Phase d → ℝ≥0∞) (i : Fin N) :
    ∫⁻ Z, f (Ψ Z i) ∂(eqTwoLaw S μ Φm Φp) ≤
      ∫⁻ Z, (2 : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (Φm Z) j) +
        (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) j)) ∂μ := by
  set ν := mixLaw (μ.map Φm) (μ.map fun Z l => ((S (Φp Z l).1), S (Φp Z l).2)) with hν
  set c := ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹)
  -- relabelling step
  have hsymm : ∫⁻ Z, f (Ψ Z i) ∂(symmLaw ν) ≤ ∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j) ∂ν := by
    rw [symmLaw, lintegral_smul_measure, lintegral_finsetSum_measure]
    calc c * ∑ σ : Equiv.Perm (Fin N), ∫⁻ Z, f (Ψ Z i) ∂(ν.map fun Z : Config d N => Z ∘ σ)
        ≤ c * ∑ σ : Equiv.Perm (Fin N), ∫⁻ Z, f (Ψ Z (σ i)) ∂ν := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) zero_le
          refine (lintegral_map_le (fun Z => f (Ψ Z i)) (measurable_comp_perm σ).aemeasurable).trans
            (le_of_eq ?_)
          congr 1; funext Z; rw [hΨ]; rfl
      _ ≤ c * ∫⁻ Z, ∑ σ : Equiv.Perm (Fin N), f (Ψ Z (σ i)) ∂ν := by
          exact mul_le_mul_of_nonneg_left (sum_lintegral_le_lintegral_sum _ _) zero_le
      _ = ∫⁻ Z, c * ∑ σ : Equiv.Perm (Fin N), f (Ψ Z (σ i)) ∂ν := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by simp [Fintype.card_ne_zero]))]
      _ = ∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j) ∂ν := by
          congr 1; funext Z; exact perm_avg_eq hN (fun j => f (Ψ Z j)) i
  refine hsymm.trans ?_
  -- branch step
  rw [hν, mixLaw, lintegral_smul_measure, lintegral_add_measure]
  calc (2 : ℝ≥0∞)⁻¹ * (∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j) ∂(μ.map Φm) +
        ∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j) ∂(μ.map fun Z l => ((S (Φp Z l).1), S (Φp Z l).2)))
      ≤ (2 : ℝ≥0∞)⁻¹ * (∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (Φm Z) j) ∂μ +
        ∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) j) ∂μ) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
        · exact lintegral_map_le (fun Z => (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j)) hΦm
        · exact lintegral_map_le (fun Z => (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ Z j))
            ((measurable_phaseMap S).comp_aemeasurable hΦp)
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ Z, ((N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (Φm Z) j) +
        (N : ℝ≥0∞)⁻¹ * ∑ j, f (Ψ (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) j)) ∂μ := by
        exact mul_le_mul_of_nonneg_left (le_lintegral_add _ _) zero_le
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp)]

/-- Pointwise eq:time: for `φ` with values in `[0,1]`, `φ + φ ∘ S ≤ 1` and Lipschitz constant `L`,
the branch-and-label average is at most `1/2 + (L/2) · N⁻¹ Σ_j |y_j - x_j|`. -/
theorem eqTime_pointwise (hN : 0 < N) (S : Pos d ≃ₗᵢ[ℝ] Pos d) {φ : Pos d → ℝ} {L : NNReal}
    (hφS : ∀ x, φ x + φ (S x) ≤ 1) (hL : LipschitzWith L φ) (x y : Fin N → Pos d) :
    (2 : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j, φ (x j) + (N : ℝ)⁻¹ * ∑ j, φ (S (y j))) ≤
      1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * ∑ j, ‖y j - x j‖) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hj : ∀ j, φ (x j) + φ (S (y j)) ≤ 1 + L * ‖y j - x j‖ := by
    intro j
    have h1 := hφS (x j)
    have h2 : φ (S (y j)) - φ (S (x j)) ≤ L * ‖y j - x j‖ := by
      have := hL.dist_le_mul (S (y j)) (S (x j))
      rw [Real.dist_eq, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] at this
      exact (le_abs_self _).trans this
    linarith
  have hsum : ∑ j, (φ (x j) + φ (S (y j))) ≤ ∑ j : Fin N, (1 + L * ‖y j - x j‖) :=
    Finset.sum_le_sum fun j _ => hj j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have key : (N : ℝ)⁻¹ * ∑ j, φ (x j) + (N : ℝ)⁻¹ * ∑ j, φ (S (y j)) ≤
      1 + L * ((N : ℝ)⁻¹ * ∑ j, ‖y j - x j‖) := by
    rw [← mul_add]
    have : (N : ℝ)⁻¹ * (∑ j, φ (x j) + ∑ j, φ (S (y j))) ≤ (N : ℝ)⁻¹ * (N + L * ∑ j, ‖y j - x j‖) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNr.le)
    calc (N : ℝ)⁻¹ * (∑ j, φ (x j) + ∑ j, φ (S (y j))) ≤ (N : ℝ)⁻¹ * (N + L * ∑ j, ‖y j - x j‖) := this
      _ = 1 + L * ((N : ℝ)⁻¹ * ∑ j, ‖y j - x j‖) := by field_simp
  linarith

/-- The branch-and-label average in `ℝ≥0∞` of nonnegative reals is the `ofReal` of the real average. -/
theorem ennreal_branch_avg_eq (hN : 0 < N) (a b : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (2 : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (a j) + (N : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (b j)) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j, a j + (N : ℝ)⁻¹ * ∑ j, b j)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsa : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hsb : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun j _ => ha j, ENNReal.ofReal_sum_of_nonneg fun j _ => hb j,
    ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- eq:time in integrated form: if the branch-and-label average of a nonnegative test is at most `b`
for `μ`-a.e. central configuration, then so is the label-`i` expectation under eq:two. -/
theorem integral_eqTwoLaw_le (hN : 0 < N) (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    [IsProbabilityMeasure μ]
    {Φm Φp : Config d N → Config d N} (hΦm : AEMeasurable Φm μ) (hΦp : AEMeasurable Φp μ)
    (Ψ : Config d N → Config d N)
    (hΨ : ∀ Z (σ : Equiv.Perm (Fin N)), Ψ (Z ∘ σ) = Ψ Z ∘ σ) {φ : Pos d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    {b : ℝ} (hb : 0 ≤ b)
    (hpt : ∀ᵐ Z ∂μ, (2 : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j, φ (Ψ (Φm Z) j).1 +
        (N : ℝ)⁻¹ * ∑ j, φ (Ψ (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) j).1) ≤ b)
    (i : Fin N) :
    ∫ Z, φ (Ψ Z i).1 ∂(eqTwoLaw S μ Φm Φp) ≤ b := by
  by_cases hm : AEStronglyMeasurable (fun Z => φ (Ψ Z i).1) (eqTwoLaw S μ Φm Φp)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun Z => hφ0 _) hm]
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    refine (lintegral_eqTwoLaw_le hN S μ hΦm hΦp Ψ hΨ (fun z => ENNReal.ofReal (φ z.1)) i).trans ?_
    calc _ ≤ ∫⁻ _, ENNReal.ofReal b ∂μ := by
          refine lintegral_mono_ae (hpt.mono fun Z hZ => ?_)
          rw [ennreal_branch_avg_eq hN _ _ (fun j => hφ0 _) (fun j => hφ0 _)]
          exact ENNReal.ofReal_le_ofReal hZ
      _ = ENNReal.ofReal b := by simp
  · rw [integral_undef fun h => hm h.aestronglyMeasurable]
    exact hb

end KineticRiesz.Impl.LaneG.Failure
