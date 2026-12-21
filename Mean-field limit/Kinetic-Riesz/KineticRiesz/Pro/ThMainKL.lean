module

public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.Impl.LaneF.RestoreEntropy
public import KineticRiesz.Frozen.LaneF.ConfigMeas
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

theorem ref_shift_aux {α : Type*} [MeasurableSpace α] {P μ ν : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ≥0∞} (hc0 : C ≠ 0) (hcf : C ≠ ⊤) (hdom : μ ≤ C • ν)
    (hac : P ≪ μ) : ∀ᵐ x ∂P, llr P ν x ≤ llr P μ x + Real.log C.toReal := by
  have hμν := restore_ac_of_le_smul hdom
  have hPν := hac.trans hμν
  filter_upwards [hPν.ae_le (restore_rnDeriv_le_of_le_smul _ _ hc0 hcf hdom),
    hPν.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ν) hac), exp_llr_of_ac P ν hPν,
    exp_llr_of_ac P μ hac] with x h1 h2 h3 h4
  rw [← Real.exp_le_exp, Real.exp_add, h3, h4, Real.exp_log (ENNReal.toReal_pos hc0 hcf),
    ← h2, Pi.mul_apply, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hcf h1) ENNReal.toReal_nonneg

theorem ref_shift {α : Type*} [MeasurableSpace α] {P μ ν : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ≥0∞} (hc0 : C ≠ 0) (hcf : C ≠ ⊤) (hdom : μ ≤ C • ν) :
    klDiv P ν ≤ klDiv P μ + ENNReal.ofReal (Real.log C.toReal) := by
  by_cases htop : klDiv P μ = ⊤
  · simp [htop]
  obtain ⟨hac,hint⟩ := klDiv_ne_top_iff.1 htop
  have hPν := hac.trans (restore_ac_of_le_smul hdom)
  have hu := ref_shift_aux hc0 hcf hdom hac

  have hupper := hint.add (integrable_const (Real.log C.toReal))
  have hlow : Integrable (fun x => (ν.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
  have hi : Integrable (llr P ν) P := by
    refine (hupper.norm.add hlow).mono' (stronglyMeasurable_llr _ _).aestronglyMeasurable ?_
    filter_upwards [hu, exp_neg_llr hPν] with x h1 h2
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact abs_le'.2 ⟨h1.trans (le_add_of_le_of_nonneg (le_abs_self _) ENNReal.toReal_nonneg),
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans (h2.le.trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  have hbound := integral_mono_ae hi hupper hu
  simp only [Pi.add_apply] at hbound
  rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul] at hbound
  rw [klDiv_of_ac_of_integrable hPν hi, klDiv_of_ac_of_integrable hac hint,
    probReal_univ, probReal_univ, probReal_univ, add_sub_cancel_right, add_sub_cancel_right]
  exact (ENNReal.ofReal_le_ofReal hbound).trans ENNReal.ofReal_add_le

def blend {α : Type*} [MeasurableSpace α] (a : ℝ) (P R : Measure α) : Measure α :=
  ENNReal.ofReal a • P + ENNReal.ofReal (1-a) • R

variable {a : ℝ}
theorem pi_dom {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 < a) (h : ENNReal.ofReal a • μ ≤ ν) (k : ℕ) :
    (Measure.pi fun _ : Fin k => μ) ≤
      ((ENNReal.ofReal a)⁻¹ ^ k) • (Measure.pi fun _ : Fin k => ν) := by
  have h0 := (ENNReal.ofReal_pos.2 ha).ne'
  have h' : μ ≤ (ENNReal.ofReal a)⁻¹ • ν := by
    intro s
    calc
      _ = (ENNReal.ofReal a)⁻¹ * ((ENNReal.ofReal a • μ) s) := by
        rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right (h s) _
  have hc := ENNReal.inv_ne_top.2 h0
  have : IsFiniteMeasure ((ENNReal.ofReal a)⁻¹ • ν) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc.lt_top
  have hp := restore_pi_mono h' k
  rwa [restore_pi_smul ν hc k] at hp


theorem entropy_blend {P : Measure (Config d k)} [IsProbabilityMeasure P]
    {μ r ν : Measure (Phase d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure r]
    [IsProbabilityMeasure ν] (ha : 0 < a) (ha1 : a < 1) (hm : blend a μ r = ν) :
    klDiv (blend a P (Measure.pi fun _ => r)) (Measure.pi fun _ => ν) ≤
      klDiv P (Measure.pi fun _ => μ) + ENNReal.ofReal (k * Real.binEntropy a) := by
  have hμ : ENNReal.ofReal a • μ ≤ ν := by rw [← hm]; exact fun s => le_self_add
  have hr : ENNReal.ofReal (1-a) • r ≤ ν := by rw [← hm]; exact fun s => le_add_self
  have hb : 0 < 1-a := sub_pos.2 ha1
  have hb1 : 1-a < 1 := sub_lt_self _ ha
  have h0 (c : ℝ) : ((ENNReal.ofReal c)⁻¹)^k ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hfin {c : ℝ} (hc : 0 < c) : ((ENNReal.ofReal c)⁻¹)^k ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  have hdom := pi_dom ha hμ k
  by_cases htop : klDiv P (Measure.pi fun _ => μ) = ⊤
  · simp [htop]
  have hac := (klDiv_ne_top_iff.1 htop).1.trans (restore_ac_of_le_smul hdom)
  have hkm := restore_klDiv_mix_upper P (Measure.pi fun _ : Fin k => r)
    (Measure.pi fun _ => ν) hac (h0 _) (hfin hb) (pi_dom hb hr k) hb hb1
  rw [sub_sub_cancel] at hkm
  have hs := ref_shift (P := P) (h0 _) (hfin ha) hdom
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le, Real.log_pow] at hs
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hb.le, Real.log_pow] at hkm
  refine hkm.trans ((add_le_add_left (mul_le_mul_right hs (ENNReal.ofReal a)) _).trans ?_)
  rw [mul_add, add_assoc]

  refine add_le_add (mul_le_of_le_one_left zero_le (by simpa using ha1.le)) ?_
  have hla : 0 ≤ Real.log a⁻¹ := Real.log_nonneg (one_le_inv₀ ha |>.2 ha1.le)
  have hlb : 0 ≤ Real.log (1-a)⁻¹ := Real.log_nonneg (one_le_inv₀ hb |>.2 hb1.le)
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← restore_binEntropy_eq, Real.log_inv, Real.log_inv]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))


theorem entropy_tendsto (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => ENNReal.ofReal (Real.binEntropy (a n))) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal ((Real.binEntropy_continuous.tendsto 1).comp ha)

theorem entropy_per_particle
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) (ha0 : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1)
    (μ r : ℕ → Measure (Phase d)) (ν : Measure (Phase d))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (r n)]
    [IsProbabilityMeasure ν] (hm : ∀ n, blend (a n) (μ n) (r n) = ν) :
    Tendsto (fun n => klDiv (blend (a n) (Measure.pi fun _ : Fin n => μ n)
      (Measure.pi fun _ => r n)) (Measure.pi fun _ => ν) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (entropy_tendsto a ha) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := entropy_blend (P := Measure.pi fun _ : Fin n => μ n) (ha0 n) (ha1 n) (hm n)
  rw [klDiv_self, zero_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    mul_comm] at hh
  exact (ENNReal.div_le_iff (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)).2 hh

