module

public import KineticRiesz.Pro.ThMainPaths
public import KineticRiesz.Pro.ThMainMix
public import KineticRiesz.Impl.LaneE.X5cPath
public import KineticRiesz.Frozen.Shared.IsRieszCharSol

/-! Transfer the path comparison by testing how far a characteristic is
from the limit characteristic through its own initial point. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.X5c

variable {d N : ℕ} {s T : ℝ} {γ γ' : Phase d → Trace d T}

theorem risk_blend_le {P R : Measure (Config d N)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 ≤ s) (hγ : Measurable γ) :
    risk s γ (blend a P R) ≤ risk s γ P + (1-a) := by
  let X := fun Z : Config d N => (N : ℝ)⁻¹ * ∑ i, loss s γ Z i
  have hi (μ : Measure (Config d N)) [IsProbabilityMeasure μ] : Integrable X μ :=
    (integrable_finsetSum _ fun i _ => loss_int hs hγ i).const_mul _
  have h1 : risk s γ R ≤ 1 := by
    calc
      _ ≤ ∫ _Z, (1 : ℝ) ∂R := by
        apply integral_mono (hi R) (integrable_const _)
        intro Z
        have hsum : (∑ i, loss s γ Z i) ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
        apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N : ℝ)⁻¹))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rcases eq_or_ne (N : ℝ) 0 with h|h
        · simp [h]
        · exact (inv_mul_cancel₀ h).le
      _ = 1 := by simp
  change (∫ Z, X Z ∂(blend a P R)) ≤ _
  rw [blend, integral_add_measure ((hi P).smul_measure ENNReal.ofReal_ne_top)
      ((hi R).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1.le),
      smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left (risk_nn _ _ _) ha1.le)
    (mul_le_of_le_one_right (sub_nonneg.mpr ha1.le) h1)

theorem risk_change {P : Measure (Config d N)} [IsProbabilityMeasure P] (hs : 0 ≤ s)
    (hγ : Measurable γ) (hγ' : Measurable γ') (hsym : IsSymmetric P) (i : Fin N)
    {ν : Measure (Phase d)} (hmap : P.map (fun Z => Z i) = ν) :
    risk s γ P ≤ risk s γ' P + ∫ z, min 1 (dist (γ' z) (γ z)) ∂ν := by
  let D := fun z => min 1 (dist (γ' z) (γ z))
  have hD : Measurable D := measurable_const.min (hγ'.dist hγ)
  have hi : Integrable (fun Z => D (Z i)) P :=
    (integrable_const (1 : ℝ)).mono' (hD.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D (Z i) from le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
  change _ ≤ _ + ∫ z, D z ∂ν
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hD.aestronglyMeasurable,
    ← loss_expect hs hγ hsym i, ← loss_expect hs hγ' hsym i,
    ← integral_add (loss_int hs hγ' i) hi]
  refine integral_mono (loss_int hs hγ i) ((loss_int hs hγ' i).add hi) fun Z => ?_
  let x := pathOf (odeField s 1) T Z i
  let y := γ' (Z i)
  let z := γ (Z i)
  change min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z)
  rcases le_total 1 (dist x y) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
  rw [min_eq_right h]
  rcases le_total 1 (dist y z) with h'|h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
  rw [min_eq_right h']
  exact (min_le_right _ _).trans (dist_triangle _ _ _)

theorem first_label {u : ℕ → Phase d → ℝ} (hu : ∀ j, IsProbDensity (u j))
    {P : (j : ℕ) → Measure (Config d j)}
    (h1 : ∀ n, marg 1 n (P (1+n)) = prodLaw (u (1+n)) 1) (j : ℕ) (hj : 1 ≤ j) :
    ∃ i : Fin j, (P j).map (fun Z => Z i) = densMeas (u j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := restore_densMeas_isProb (hu (1+n))
  refine ⟨Fin.castAdd n 0, ?_⟩
  let π := fun Z : Config d (1+n) => fun i : Fin 1 => Z (Fin.castAdd n i)
  have hm : Measurable π := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have h := h1 n
  change (P (1+n)).map π = _ at h
  change (P (1+n)).map ((fun X : Config d 1 => X 0) ∘ π) = _
  rw [← Measure.map_map (measurable_pi_apply _) hm, h]
  exact (measurePreserving_eval (fun _ : Fin 1 => densMeas (u (1+n))) 0).map_eq

theorem risk_transfer (hs : 0 ≤ s) (hT : 0 < T) {f : Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f T Φ)
    {u : ℕ → Phase d → ℝ} (hu : ∀ j, IsProbDensity (u j))
    {Φj : ℕ → ℝ → Phase d → Phase d}
    (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc (0 : ℝ) T ×ˢ univ))
    (hsj : ∀ᶠ j in atTop, IsRieszCharSol s (u j) T (Φj j))
    (hweak : ∀ φ : BoundedContinuousFunction (Trace d T) ℝ,
      Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (u j))) atTop
        (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f))))
    {P : (j : ℕ) → Measure (Config d j)} [∀ j, IsProbabilityMeasure (P j)]
    (hsym : ∀ j, IsSymmetric (P j))
    (h1 : ∀ n, marg 1 n (P (1+n)) = prodLaw (u (1+n)) 1)
    (hr : Tendsto (fun j => risk s (charPathOf (hcj j)) (P j)) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (ha1 : ∀ j, a j < 1) (hat : Tendsto a atTop (𝓝 1))
    (R : (j : ℕ) → Measure (Config d j)) [∀ j, IsProbabilityMeasure (R j)] :
    Tendsto (fun j => risk s (charPathOf hΦ.flow_continuous) (blend (a j) (P j) (R j)))
      atTop (𝓝 0) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let γ := charPathOf hΦ.flow_continuous
  have hγ : Continuous γ := continuous_charPathOf _
  let D := fun p : Trace d T => min 1 (dist p (γ (p t₀)))
  have hD : Continuous D :=
    continuous_const.min (continuous_id.dist (hγ.comp (continuous_eval_const t₀)))
  let φ : BoundedContinuousFunction (Trace d T) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨D, hD⟩ 1 (by
      intro x y
      change dist (D x) (D y) ≤ 1
      have hle : ∀ p, D p ≤ 1 := fun _ => min_le_left _ _
      have hnn : ∀ p, 0 ≤ D p := fun _ => le_min zero_le_one dist_nonneg
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hle x, hle y, hnn x, hnn y])
  have hz : ∀ z, φ (γ z) = 0 := by
    intro z
    have h0 : γ z t₀ = z := by
      change Φ 0 z = z
      rw [hΦ.flow_eq z 0 t₀.property, intervalIntegral.integral_same, add_zero]
    change min 1 (dist (γ z) (γ (γ z t₀))) = 0
    simp [h0]
  have hconv := hweak φ
  change Tendsto _ _ (𝓝 (∫ z, φ (γ z) ∂densMeas f)) at hconv
  simp only [hz, integral_zero] at hconv
  have hupp := (hr.add hconv).add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hat)
  simp only [sub_self, add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun _ => risk_nn _ _ _) ?_
  filter_upwards [hsj, eventually_ge_atTop 1] with j hj hj1
  obtain ⟨i, hi⟩ := first_label hu h1 j hj1
  have he : ∀ z, φ (charPathOf (hcj j) z) =
      min 1 (dist (charPathOf (hcj j) z) (γ z)) := by
    intro z
    have h0 : charPathOf (hcj j) z t₀ = z := by
      change Φj j 0 z = z
      rw [hj.flow_eq z 0 t₀.property, intervalIntegral.integral_same, add_zero]
    change min 1 (dist (charPathOf (hcj j) z) (γ (charPathOf (hcj j) z t₀))) = _
    rw [h0]
  simp only [he]
  exact (risk_blend_le (ha j) (ha1 j) hs hγ.measurable).trans
    (add_le_add_left (risk_change hs hγ.measurable (char_meas (hcj j)) (hsym j) i hi) _)

#print axioms risk_transfer
end KineticRiesz.Pro.ThMain
