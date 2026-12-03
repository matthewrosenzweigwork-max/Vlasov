import Mathlib
import TerminalFieldCoulomb.Banuelos.ConvolutionL2
import TerminalFieldCoulomb.Banuelos.CZDecomposition
open MeasureTheory Set Metric Convolution ContinuousLinearMap
open scoped ENNReal

/-!
# Weak type `(1,1)` for `f ↦ K ⋆ f` from an `L²` bound and the Hörmander condition (sup carrier)

For `K : (Fin n → ℝ) → ℝ` measurable with `K ∈ L²`, an `L²` operator bound for `g ∈ L¹ ∩ L²` and the
Hörmander integral condition `∫_{‖z‖ ≥ 2ℓ} |K(z-w) - K z| dz ≤ H` for `‖w‖ ≤ ℓ/2`, the convolution
`K ⋆ f` (Bochner, `convolution_def`) of every `f ∈ L¹` is of weak type `(1,1)` with an explicit constant.
Proof: Calderón–Zygmund decomposition (`cz_decomposition`), `L²` Chebyshev for the good part, and the
cube-wise cancellation estimate `lintegral_conv_compl_le` for the bad part off the dilated cubes.
-/

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

/-- The convolution integral in the `y`-form. -/
theorem conv_eq_integral (K f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (K ⋆[mul ℝ ℝ] f) x = ∫ y, K (x - y) * f y := by
  rw [convolution_def]
  simp only [mul_apply']
  rw [← integral_sub_left_eq_self (fun y => K (x - y) * f y) volume x]
  simp

/-- `L² * L¹`: the absolute convolution integral is finite a.e. -/
theorem lintegral_conv_enorm_sq_le {K f : (Fin n → ℝ) → ℝ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤ (∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ t, ‖f t‖ₑ) ^ 2 := by
  have hKm : AEMeasurable (fun t => ‖K t‖ₑ) volume := hK.enorm
  have hfm : AEMeasurable (fun t => ‖f t‖ₑ) volume := hf.enorm
  have hfsq : ∀ x : Fin n → ℝ, AEMeasurable (fun t => ‖f (x - t)‖ₑ) volume := fun x =>
    hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  have hh : ∀ w : ℝ≥0∞, (w ^ (1/2:ℝ)) ^ 2 = w := by
    intro w; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ x : Fin n → ℝ, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤
      (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
    intro x
    have h2 : (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤
        (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) * ∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2 := by
      have := lintegral_mul_sq_le volume (a := fun t => ‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ))
        (b := fun t => ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) (hKm.mul ((hfsq x).pow_const _)) ((hfsq x).pow_const _)
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine lintegral_congr fun t => ?_
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h3 : (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
      refine lintegral_congr fun t => ?_
      rw [mul_pow, hh]
    have h4 : (∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖f t‖ₑ := by
      rw [← lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ) x]
      refine lintegral_congr fun t => ?_
      rw [hh]
    rw [h3, h4, mul_comm] at h2
    exact h2
  have hpm : AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ‖K p.2‖ₑ ^ 2 * ‖f (p.1 - p.2)‖ₑ)
      (volume.prod volume) := by
    have a1 : AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ‖K p.2‖ₑ) (volume.prod volume) :=
      hKm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have a2 : AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (a1.pow_const 2).mul a2
  calc ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2
      ≤ ∫⁻ x, (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := lintegral_mono hpt
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ x, ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_const_mul'' _ (by exact hpm.lintegral_prod_right')]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_lintegral_swap hpm]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ∫⁻ x, ‖f x‖ₑ := by
        congr 1
        refine lintegral_congr fun t => ?_
        have hm : AEMeasurable (fun x => ‖f (x - t)‖ₑ) volume :=
          hfm.comp_quasiMeasurePreserving (measurePreserving_sub_right volume t).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) t]
    _ = _ := by
        rw [lintegral_mul_const'' _ (hKm.pow_const 2)]; ring

/-- For `K ∈ L²` and `f ∈ L¹`, the integral `∫ K(x-y) f(y) dy` converges absolutely for a.e. `x`. -/
theorem ae_integrable_kernel_mul {K f : (Fin n → ℝ) → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hf : AEStronglyMeasurable f volume) (hf1 : ∫⁻ t, ‖f t‖ₑ ≠ ∞) :
    ∀ᵐ x, Integrable (fun y => K (x - y) * f y) volume := by
  have h := lintegral_conv_enorm_sq_le hK hf
  have hlt : ∫⁻ x, (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hK2 (ENNReal.pow_ne_top hf1)) h
  have hmeas : AEMeasurable (fun x => (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2) volume := by
    have : AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ‖K p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ)
        (volume.prod volume) := by
      refine (hK.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul ?_
      exact hf.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (this.lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top' hmeas hlt] with x hx
  have hx' : ∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ < ∞ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at hx; simp at hx
  have h' : ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ < ∞ := by
    rw [← lintegral_sub_left_eq_self (fun y => ‖K (x - y)‖ₑ * ‖f y‖ₑ) x]
    simpa using hx'
  refine ⟨?_, ?_⟩
  · exact (hK.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul hf
  · simpa [HasFiniteIntegral, enorm_mul] using h'
/-- Centre of the dyadic cube `dyadicCube j k`. -/
noncomputable def cubeCenter (j : ℤ) (k : Fin n → ℤ) : Fin n → ℝ :=
  fun m => ((k m : ℝ) + 1 / 2) * 2 ^ j

theorem norm_sub_cubeCenter_le (j : ℤ) (k : Fin n → ℤ) {y : Fin n → ℝ} (hy : y ∈ dyadicCube j k) :
    ‖y - cubeCenter j k‖ ≤ 2 ^ j / 2 := by
  have hpos : (0:ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  rw [dyadicCube_eq_pi] at hy
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  have := hy m (mem_univ _)
  simp only [mem_Ico] at this
  simp only [Pi.sub_apply, cubeCenter, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [this.1, this.2]

/-- Hörmander estimate off the dilated cubes, for a mean-zero-on-each-cube `b`. -/
theorem lintegral_conv_compl_le {ι : Type*} [Countable ι] (M : ℝ) (j : ι → ℤ) (k : ι → Fin n → ℤ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => dyadicCube (j i) (k i)))
    {K b : (Fin n → ℝ) → ℝ} (hKm : Measurable K) (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞)
    {H : ℝ} (hH : ∀ ℓ : ℝ, 0 < ℓ → ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ / 2 →
      ∫⁻ z in {z : Fin n → ℝ | M * ℓ ≤ ‖z‖}, ‖K (z - w) - K z‖ₑ ≤ ENNReal.ofReal H)
    (hb : Integrable b volume) (hb0 : ∀ i, ∫ y in dyadicCube (j i) (k i), b y = 0)
    (hbΩ : ∀ y, y ∉ ⋃ i, dyadicCube (j i) (k i) → b y = 0) :
    ∫⁻ x in (⋃ i, ball (cubeCenter (j i) (k i)) (M * 2 ^ j i))ᶜ, ‖(K ⋆[mul ℝ ℝ] b) x‖ₑ ≤
      ENNReal.ofReal H * ∫⁻ y, ‖b y‖ₑ := by
  classical
  set cube : ι → Set (Fin n → ℝ) := fun i => dyadicCube (j i) (k i) with hcube
  set c : ι → Fin n → ℝ := fun i => cubeCenter (j i) (k i) with hc
  set S : Set (Fin n → ℝ) := (⋃ i, ball (c i) (M * 2 ^ j i))ᶜ with hS
  have hSm : MeasurableSet S := (isOpen_iUnion fun i => isOpen_ball).isClosed_compl.measurableSet
  have hcm : ∀ i, MeasurableSet (cube i) := fun i => measurableSet_dyadicCube _ _
  have hbm : AEStronglyMeasurable b volume := hb.1
  have hb1 : ∫⁻ t, ‖b t‖ₑ ≠ ∞ := hb.2.ne
  have hae := ae_integrable_kernel_mul hKm.aestronglyMeasurable hK2 hbm hb1
  -- pointwise bound
  have hpt : ∀ x, Integrable (fun y => K (x - y) * b y) volume → x ∈ S →
      ‖(K ⋆[mul ℝ ℝ] b) x‖ₑ ≤ ∑' i, ∫⁻ y in cube i, ‖K (x - y) - K (x - c i)‖ₑ * ‖b y‖ₑ := by
    intro x hx hxS
    rw [conv_eq_integral]
    have h1 : ∫ y, K (x - y) * b y = ∫ y in ⋃ i, cube i, K (x - y) * b y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hbΩ y hy, mul_zero]).symm
    rw [h1, integral_iUnion hcm hdisj hx.integrableOn]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
    have h2 : ∫ y in cube i, K (x - y) * b y = ∫ y in cube i, (K (x - y) - K (x - c i)) * b y := by
      have : ∫ y in cube i, (K (x - y) - K (x - c i)) * b y =
          (∫ y in cube i, K (x - y) * b y) - ∫ y in cube i, K (x - c i) * b y := by
        have e : ∫ y in cube i, (K (x - y) * b y - K (x - c i) * b y) =
            (∫ y in cube i, K (x - y) * b y) - ∫ y in cube i, K (x - c i) * b y :=
          by
            have h3 := hb.integrableOn (s := cube i)
            exact integral_sub (hx.integrableOn (s := cube i)) (h3.const_mul (K (x - c i)))
        rw [← e]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only; ring
      rw [this, integral_const_mul, hb0 i]; simp
    rw [h2]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp [enorm_mul]
  have hΦ : ∀ i, AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ‖K (p.1 - p.2) - K (p.1 - c i)‖ₑ * ‖b p.2‖ₑ) (volume.prod volume) := by
    intro i
    have a1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => K (p.1 - p.2) - K (p.1 - c i) :=
      (hKm.comp (measurable_fst.sub measurable_snd)).sub (hKm.comp (measurable_fst.sub_const _))
    exact a1.enorm.aemeasurable.mul
      (hbm.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hΦ' : ∀ i, AEMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ‖K (p.1 - p.2) - K (p.1 - c i)‖ₑ * ‖b p.2‖ₑ)
      ((volume.restrict S).prod (volume.restrict (cube i))) := fun i =>
    (hΦ i).mono_measure (by rw [Measure.prod_restrict]; exact Measure.restrict_le_self)
  have hinner : ∀ i, ∀ y ∈ cube i, ∫⁻ x in S, ‖K (x - y) - K (x - c i)‖ₑ ≤ ENNReal.ofReal H := by
    intro i y hy
    have hw := norm_sub_cubeCenter_le (j i) (k i) hy
    have hℓ : (0:ℝ) < 2 ^ j i := zpow_pos (by norm_num) _
    have hmeas : Measurable fun z : Fin n → ℝ => ‖K (z - (y - c i)) - K z‖ₑ :=
      ((hKm.comp (measurable_id.sub_const _)).sub hKm).enorm
    calc ∫⁻ x in S, ‖K (x - y) - K (x - c i)‖ₑ
        ≤ ∫⁻ x in (fun x => x - c i) ⁻¹' {z | M * 2 ^ j i ≤ ‖z‖}, ‖K (x - y) - K (x - c i)‖ₑ := by
          apply lintegral_mono_set
          intro x hx
          rw [hS] at hx
          simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
          have := hx i
          simp only [mem_ball, dist_eq_norm, not_lt] at this
          exact this
      _ = ∫⁻ z in {z : Fin n → ℝ | M * 2 ^ j i ≤ ‖z‖}, ‖K (z - (y - c i)) - K z‖ₑ := by
          have := (measurePreserving_sub_right volume (c i)).setLIntegral_comp_preimage
            (s := {z : Fin n → ℝ | M * 2 ^ j i ≤ ‖z‖})
            (measurableSet_le (f := fun _ : Fin n → ℝ => M * (2:ℝ) ^ j i) measurable_const measurable_norm) hmeas
          rw [← this]
          refine lintegral_congr fun x => ?_
          simp only [sub_sub_sub_cancel_right]
      _ ≤ _ := hH _ hℓ _ hw
  calc ∫⁻ x in S, ‖(K ⋆[mul ℝ ℝ] b) x‖ₑ
      ≤ ∫⁻ x in S, ∑' i, ∫⁻ y in cube i, ‖K (x - y) - K (x - c i)‖ₑ * ‖b y‖ₑ := by
        apply lintegral_mono_ae
        have h1 : ∀ᵐ x ∂(volume.restrict S), Integrable (fun y => K (x - y) * b y) volume :=
          ae_restrict_of_ae hae
        have h2 : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hSm
        filter_upwards [h1, h2] with x hx hxS using hpt x hx hxS
    _ = ∑' i, ∫⁻ x in S, ∫⁻ y in cube i, ‖K (x - y) - K (x - c i)‖ₑ * ‖b y‖ₑ := by
        rw [lintegral_tsum]
        intro i
        exact (hΦ' i).lintegral_prod_right'
    _ = ∑' i, ∫⁻ y in cube i, ∫⁻ x in S, ‖K (x - y) - K (x - c i)‖ₑ * ‖b y‖ₑ := by
        refine tsum_congr fun i => ?_
        exact lintegral_lintegral_swap (hΦ' i)
    _ ≤ ∑' i, ∫⁻ y in cube i, ENNReal.ofReal H * ‖b y‖ₑ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        refine setLIntegral_mono' (hcm i) fun y hy => ?_
        rw [lintegral_mul_const' _ _ enorm_ne_top]
        gcongr
        exact hinner i y hy
    _ = ENNReal.ofReal H * ∫⁻ y in ⋃ i, cube i, ‖b y‖ₑ := by
        rw [lintegral_iUnion hcm hdisj, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [lintegral_const_mul' _ _ (by simp)]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self
theorem natpow_ofReal (c : ℕ) (n : ℕ) : ((c : ℝ≥0∞)) ^ n = ENNReal.ofReal ((c : ℝ) ^ n) := by
  rw [ENNReal.ofReal_pow (by positivity)]; simp
theorem alg1 {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (n : ℕ) (I : ℝ≥0∞) :
    ((ENNReal.ofReal (α / 2))⁻¹) ^ 2 * (ENNReal.ofReal A ^ 2 * (10 ^ n * ENNReal.ofReal α * I)) =
      ENNReal.ofReal (4 * A ^ 2 * 10 ^ n / α) * I := by
  have h10 : (10 : ℝ≥0∞) ^ n = ENNReal.ofReal (10 ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h10, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hA]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring
theorem alg2 {α : ℝ} (hα : 0 < α) (M : ℝ) (hM : 0 < M) (n : ℕ) (I : ℝ≥0∞) :
    ENNReal.ofReal ((2 * M) ^ n) * (4 ^ n * (ENNReal.ofReal α)⁻¹ * I) =
      ENNReal.ofReal ((2 * M) ^ n * 4 ^ n / α) * I := by
  have h4 : (4 : ℝ≥0∞) ^ n = ENNReal.ofReal (4 ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_mul (by positivity), h4]
  rw [div_eq_mul_inv]
  ring

theorem alg3 {α H : ℝ} (hα : 0 < α) (hH : 0 ≤ H) (I : ℝ≥0∞) :
    (ENNReal.ofReal (α / 2))⁻¹ * (ENNReal.ofReal H * (2 * I)) = ENNReal.ofReal (4 * H / α) * I := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [this, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem meas_ge_le_inv_mul_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {ε : ℝ≥0∞} (h0 : ε ≠ 0) (htop : ε ≠ ∞) :
    μ {x | ε ≤ u x} ≤ ε⁻¹ * ∫⁻ x, u x ∂μ := by
  calc μ {x | ε ≤ u x} = ε⁻¹ * (ε * μ {x | ε ≤ u x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ := by gcongr; exact mul_meas_ge_le_lintegral₀ hu ε

theorem meas_gt_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) {t : ℝ} (ht : 0 < t) :
    μ {x | t < |F x|} ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ x, ‖F x‖ₑ ∂μ := by
  refine le_trans (measure_mono fun x hx => ?_)
    (meas_ge_le_inv_mul_lintegral μ hF.enorm (ε := ENNReal.ofReal t) (by simpa using ht) (by simp))
  simp only [mem_setOf_eq] at hx ⊢
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal hx.le

theorem meas_gt_abs_le_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) {t : ℝ} (ht : 0 < t) :
    μ {x | t < |F x|} ≤ ((ENNReal.ofReal t)⁻¹) ^ 2 * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have h0 : ENNReal.ofReal t ^ 2 ≠ 0 := by simpa using ht
  rw [← ENNReal.inv_pow]
  refine le_trans (measure_mono fun x hx => ?_)
    (meas_ge_le_inv_mul_lintegral μ (hF.enorm.pow_const 2) (ε := ENNReal.ofReal t ^ 2) h0 (by simp))
  simp only [mem_setOf_eq] at hx ⊢
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx.le) 2 |>.trans_eq' rfl
  
theorem eLpNorm_two_eq_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp

theorem lintegral_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_two_eq_real hg, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem volume_ball_cubeCenter (M : ℝ) (hM : 0 < M) (j : ℤ) (k : Fin n → ℤ) :
    volume (ball (cubeCenter j k) (M * 2 ^ j)) = ENNReal.ofReal ((2 * M) ^ n) * volume (dyadicCube j k) := by
  have hpos : (0:ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  rw [Real.volume_pi_ball _ (by positivity), volume_dyadicCube, Fintype.card_fin,
    show (2 * (M * (2:ℝ) ^ j)) = (2 * M) * 2 ^ j by ring, mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hpos.le]

/-- **Weak type `(1,1)` from an `L²` bound and the Hörmander integral condition** (sup carrier). -/
theorem weak_one_one_of_hormander (hn : 0 < n) {M : ℝ} (hM : 0 < M) {K : (Fin n → ℝ) → ℝ} (hKm : Measurable K)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) {A H : ℝ} (hA : 0 ≤ A) (hH0 : 0 ≤ H)
    (hL2 : ∀ g : (Fin n → ℝ) → ℝ, Integrable g volume → MemLp g 2 volume →
      eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ≤ ENNReal.ofReal A * eLpNorm g 2 volume)
    (hH : ∀ ℓ : ℝ, 0 < ℓ → ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ / 2 →
      ∫⁻ z in {z : Fin n → ℝ | M * ℓ ≤ ‖z‖}, ‖K (z - w) - K z‖ₑ ≤ ENNReal.ofReal H)
    {f : (Fin n → ℝ) → ℝ} (hf1 : Integrable f volume) {α : ℝ} (hα : 0 < α) :
    volume {x | α < |(K ⋆[mul ℝ ℝ] f) x|} ≤
      ENNReal.ofReal ((4 * A ^ 2 * 10 ^ n + (2 * M) ^ n * 4 ^ n + 4 * H) / α) * ∫⁻ x, ‖f x‖ₑ := by
  classical
  obtain ⟨Ω, 𝒬, g, b, hΩo, hne, hfae, hvolΩ, hcount, hU, hdisj, hQ, hfgb, hgQ, hgΩ, hgm, hgbd, hg1,
    hg2, hb1⟩ := cz_decomposition hn hf1 hα
  set I := ∫⁻ x, ‖f x‖ₑ with hI
  have hI0 : I ≠ ∞ := hf1.2.ne
  have hg_int : Integrable g volume := ⟨hgm, lt_of_le_of_lt hg1 hf1.2⟩
  have hbeq : b = fun x => f x - g x := funext fun x => by have := hfgb x; linarith
  have hb_int : Integrable b volume := by rw [hbeq]; exact hf1.sub hg_int
  have hg2fin : ∫⁻ x, ‖g x‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      ENNReal.ofReal_ne_top) hI0) hg2
  have hgL2' : eLpNorm g 2 volume < ∞ := by
    rw [eLpNorm_two_eq_real hgm]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg2fin
  have hgL2 : MemLp g 2 volume := hgL2'
  have : Countable 𝒬 := hcount.to_subtype
  choose j k hjk using fun Q : 𝒬 => hQ Q.1 Q.2
  have hcubeQ : ∀ i : 𝒬, i.1 = dyadicCube (j i) (k i) := fun i => (hjk i).1
  have hdisj' : Pairwise (Function.onFun Disjoint fun i : 𝒬 => dyadicCube (j i) (k i)) := by
    intro i i' hne
    have := hdisj i.2 i'.2 (fun h => hne (Subtype.ext h))
    simpa [Function.onFun, ← hcubeQ] using this
  have hUnion : ⋃ i : 𝒬, dyadicCube (j i) (k i) = Ω := by
    rw [← hU, Set.sUnion_eq_iUnion]; exact iUnion_congr fun i => (hcubeQ i).symm
  have hb0 : ∀ i : 𝒬, ∫ y in dyadicCube (j i) (k i), b y = 0 := fun i => by
    rw [← hcubeQ i]; exact (hgQ i.1 i.2).2
  have hbΩ : ∀ y, y ∉ ⋃ i : 𝒬, dyadicCube (j i) (k i) → b y = 0 := fun y hy => by
    rw [hUnion] at hy; exact (hgΩ y hy).2
  have hHor := lintegral_conv_compl_le M j k hdisj' hKm hK2 hH hb_int hb0 hbΩ
  set Ωs : Set (Fin n → ℝ) := ⋃ i : 𝒬, ball (cubeCenter (j i) (k i)) (M * 2 ^ j i) with hΩs
  have hΩsm : MeasurableSet Ωs := (isOpen_iUnion fun i => isOpen_ball).measurableSet
  have hcm : ∀ i : 𝒬, MeasurableSet (dyadicCube (j i) (k i)) := fun i => measurableSet_dyadicCube _ _
  have hvolΩs : volume Ωs ≤ ENNReal.ofReal ((2 * M) ^ n) * (4 ^ n * (ENNReal.ofReal α)⁻¹ * I) := by
    calc volume Ωs ≤ ∑' i : 𝒬, volume (ball (cubeCenter (j i) (k i)) (M * 2 ^ j i)) :=
          measure_iUnion_le _
      _ = ENNReal.ofReal ((2 * M) ^ n) * ∑' i : 𝒬, volume (dyadicCube (j i) (k i)) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun i => volume_ball_cubeCenter M hM _ _
      _ = ENNReal.ofReal ((2 * M) ^ n) * volume Ω := by
          rw [← hUnion, measure_iUnion hdisj' hcm]
      _ ≤ _ := by gcongr
  have hKg := hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hg_int.1
  have hKb := hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hb_int.1
  have haeg := ae_integrable_kernel_mul hKm.aestronglyMeasurable hK2 hg_int.1 hg_int.2.ne
  have haeb := ae_integrable_kernel_mul hKm.aestronglyMeasurable hK2 hb_int.1 hb_int.2.ne
  have hsplit : ∀ᵐ x, (K ⋆[mul ℝ ℝ] f) x = (K ⋆[mul ℝ ℝ] g) x + (K ⋆[mul ℝ ℝ] b) x := by
    filter_upwards [haeg, haeb] with x h1 h2
    simp only [conv_eq_integral]
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hfgb y]; ring
  -- good part
  have hgpart : volume {x | α / 2 < |(K ⋆[mul ℝ ℝ] g) x|} ≤
      ENNReal.ofReal (4 * A ^ 2 * 10 ^ n / α) * I := by
    refine (meas_gt_abs_le_sq volume hKg (by positivity)).trans ?_
    rw [← alg1 hα hA n I]
    gcongr
    rw [lintegral_sq_eq_eLpNorm_sq hKg]
    calc eLpNorm (K ⋆[mul ℝ ℝ] g) 2 volume ^ 2 ≤ (ENNReal.ofReal A * eLpNorm g 2 volume) ^ 2 := by
          gcongr; exact hL2 g hg_int hgL2
      _ = ENNReal.ofReal A ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
          rw [mul_pow, lintegral_sq_eq_eLpNorm_sq hgm]
      _ ≤ _ := by gcongr
  -- bad part
  have hbpart : volume {x | α / 2 < |(K ⋆[mul ℝ ℝ] b) x|} ≤
      ENNReal.ofReal ((2 * M) ^ n) * (4 ^ n * (ENNReal.ofReal α)⁻¹ * I) + ENNReal.ofReal (4 * H / α) * I := by
    have hsub : {x | α / 2 < |(K ⋆[mul ℝ ℝ] b) x|} ⊆
        Ωs ∪ {x | α / 2 < |(K ⋆[mul ℝ ℝ] b) x|} ∩ Ωsᶜ := by
      intro x hx
      by_cases h : x ∈ Ωs
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hvolΩs ?_))
    rw [← Measure.restrict_apply' hΩsm.compl]
    refine (meas_gt_abs_le _ (hKb.mono_measure Measure.restrict_le_self) (by positivity)).trans ?_
    rw [← alg3 hα hH0 I]
    gcongr
    refine hHor.trans ?_
    gcongr
  calc volume {x | α < |(K ⋆[mul ℝ ℝ] f) x|}
      ≤ volume ({x | α / 2 < |(K ⋆[mul ℝ ℝ] g) x|} ∪ {x | α / 2 < |(K ⋆[mul ℝ ℝ] b) x|}) := by
        refine measure_mono_ae ?_
        filter_upwards [hsplit] with x hx hxa
        have hxa : α < |(K ⋆[mul ℝ ℝ] f) x| := hxa
        rw [hx] at hxa
        by_contra hcon
        simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hcon
        linarith [abs_add_le ((K ⋆[mul ℝ ℝ] g) x) ((K ⋆[mul ℝ ℝ] b) x), hcon.1, hcon.2]
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * A ^ 2 * 10 ^ n / α) * I +
        (ENNReal.ofReal ((2 * M) ^ n) * (4 ^ n * (ENNReal.ofReal α)⁻¹ * I) + ENNReal.ofReal (4 * H / α) * I) :=
        add_le_add hgpart hbpart
    _ = _ := by
        rw [alg2 hα M hM, ← add_assoc, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3; ring
end TerminalFieldCoulomb.Banuelos
