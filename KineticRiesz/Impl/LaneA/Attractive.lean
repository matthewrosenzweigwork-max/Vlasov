module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Velocity ordering bounds the attractive energy without a convolution inequality.
When ‖w‖ ≤ ‖v‖, zoom spatial differences by R=max(1,‖v‖) and velocities by R⁻¹.
The two Jacobians cancel. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneA.Attractive
open MeasureTheory Real Set Metric Filter Topology
open scoped ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Z (d : ℕ) := E d × E d

variable {d : ℕ} {s R : ℝ}

def a (s : ℝ) (u : E d) := (ball (0 : E d) 1).indicator (fun x => ‖x‖ ^ (-s)) u
def b (u : E d) := (closedBall (0 : E d) 1).indicator (fun _ => (1 : ℝ)) u

theorem a_nonneg (s : ℝ) (x : E d) : 0 ≤ a s x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem b_nonneg (x : E d) : 0 ≤ b x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem a_int (hs : 0 < s) (hd : s < (d : ℝ)) :
    Integrable (a s) (volume : Measure (E d)) := by
  have hdim : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hd' : 0 < d := by exact_mod_cast hs.trans hd
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by rw [hdim]; exact hd')
    (by rw [hdim]; exact hd) ?_ ?_
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),one_mul]
  · exact ((measurable_id.norm.pow_const (-s))).aestronglyMeasurable

theorem b_int : Integrable b (volume : Measure (E d)) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
  exact integrableOn_const (measure_closedBall_lt_top).ne

def box (s R : ℝ) (x : E d) (z : Z d) : ℝ := a s (R • (x-z.1)) * b (R⁻¹ • z.2)

theorem box_nonneg (s R : ℝ) (x : E d) (z : Z d) : 0 ≤ box s R x z :=
  mul_nonneg (a_nonneg _ _) (b_nonneg _)

def normC (d : ℕ) (s : ℝ) := (∫ x : E d, a s x) * ∫ v : E d, b v

theorem box_data (hs : 0 < s) (hd : s < (d : ℝ)) (hR : 0 < R) (x : E d) :
    Integrable (box s R x) volume ∧ (∫ z, box s R x z) = normC d s := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (E d)) x
  have ha : Integrable (fun u : E d => a s (R • u)) (volume : Measure (E d)) := (a_int hs hd).comp_smul hR.ne'
  have hp : Integrable (fun y : E d => a s (R • (x-y))) (volume : Measure (E d)) := hmp.integrable_comp_of_integrable ha
  have hb : Integrable (fun v : E d => b (R⁻¹ • v)) (volume : Measure (E d)) := b_int.comp_smul (inv_ne_zero hR.ne')
  have hx : (∫ y, a s (R • (x-y))) = ∫ u : E d, a s (R • u) := by
    have h := integral_map hmp.measurable.aemeasurable (f := fun u : E d => a s (R • u))
      (by rw [hmp.map_eq];exact ha.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  rw [Measure.volume_eq_prod]
  refine ⟨hp.mul_prod hb,?_⟩
  unfold box
  rw [integral_prod_mul (fun y => a s (R • (x-y))) (fun v : E d => b (R⁻¹ • v)),
    hx, Measure.integral_comp_smul_of_nonneg (volume : Measure (E d)) _ _ (hR := hR.le),
    Measure.integral_comp_smul_of_nonneg (volume : Measure (E d)) _ _ (hR := (inv_pos.mpr hR).le),inv_pow,inv_inv,
    smul_eq_mul,smul_eq_mul]
  unfold normC
  field_simp

def ordered (s : ℝ) (z y : Z d) : ℝ :=
  if ‖y.2‖ ≤ ‖z.2‖ then ‖z.1 - y.1‖ ^ (-s) else 0

theorem ordered_nonneg (s : ℝ) (z y : Z d) : 0 ≤ ordered s z y := by
  unfold ordered; split <;> positivity

theorem ordered_bound (hs : 0 < s) (hR : 0 < R) (z y : Z d) (hz : ‖z.2‖ ≤ R) :
    ordered s z y ≤ R ^ s * (1 + box s R z.1 y) := by
  have h0 := box_nonneg s R z.1 y
  unfold ordered
  split
  next hv =>
    by_cases hr : ‖R • (z.1-y.1)‖ < 1
    · have hb : R⁻¹ • y.2 ∈ closedBall (0 : E d) 1 := by
        rw [mem_closedBall,dist_zero_right,norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
          inv_mul_le_iff₀ hR,mul_one]
        exact hv.trans hz
      have ha : R • (z.1-y.1) ∈ ball (0 : E d) 1 := by simpa using hr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg hR.le s))
      unfold box a b
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, mul_one,
        norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _),
        Real.rpow_neg hR.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR s).ne',
        one_mul]
    · rw [norm_smul, Real.norm_of_nonneg hR.le] at hr
      have h : R⁻¹ ≤ ‖z.1-y.1‖ := by
        rw [← one_div,div_le_iff₀' hR]; exact le_of_not_gt hr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0)
        (Real.rpow_nonneg hR.le s))
      rw [mul_one,← inv_inv (R^s), ← Real.inv_rpow hR.le,
        ← Real.rpow_neg (inv_pos.mpr hR).le]
      exact Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hR) h (neg_nonpos.mpr hs.le)
  next => positivity

variable {μ : Measure (Z d)} [IsProbabilityMeasure μ] {M : ℝ≥0∞}
theorem ordered_integral (hs : 0 < s) (hd : s < (d : ℝ)) (hμ : μ ≤ M • volume) (hM : M ≠ ∞)
    (z : Z d) :
    Integrable (ordered s z) μ ∧
      (∫ y, ordered s z y ∂μ) ≤ (max 1 ‖z.2‖) ^ s * (1 + M.toReal * normC d s) := by
  let T := max 1 ‖z.2‖
  have hp : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hv : ‖z.2‖ ≤ T := le_max_right _ _
  obtain ⟨hi,he⟩ := box_data hs hd hp z.1
  have hi' := hi.smul_measure hM
  have hj := hi'.mono_measure hμ
  have hle : (∫ y, box s T z.1 y ∂μ) ≤ M.toReal * normC d s := by
    apply (integral_mono_measure hμ (ae_of_all _ (box_nonneg s T z.1)) hi').trans_eq
    rw [integral_smul_measure,smul_eq_mul,he]
  have hk : Integrable (fun y => T ^ s * (1 + box s T z.1 y)) μ :=
    ((integrable_const _).add hj).const_mul _
  have hA : Measurable (ordered s z) := by
    unfold ordered
    apply Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) _
      measurable_const
    fun_prop
  have hm : Integrable (ordered s z) μ := by
    refine hk.mono' hA.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (ordered_nonneg s z y)]
    exact ordered_bound hs hp z y hv
  refine ⟨hm,(integral_mono hm hk (fun y => ordered_bound hs hp z y hv)).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hj,integral_const,
    probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (Real.rpow_nonneg hp.le _)

theorem small_power (hs : 0 ≤ s) (hs2 : s < 2) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (max 1 t) ^ s * A ≤ C + ε * t ^ 2 := by
  have hlim : Tendsto (fun t : ℝ => t ^ (-(2-s)) * |A|) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hs2)).mul_const |A|
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds he))
  let S := max 1 R
  have hS : 1 ≤ S := le_max_left _ _
  have hpS : 0 < S := zero_lt_one.trans_le hS
  refine ⟨S ^ s * |A|, fun t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (ht.trans (le_max_right _ _)) s)).trans
  rcases le_total t S with h|h
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (max_le hS h) hs)
        (abs_nonneg A)) (by positivity)
  rw [max_eq_right (hS.trans h)]
  have hp := hpS.trans_le h
  have ht' : t ^ (-(2-s)) * |A| < ε := hR t ((le_max_right _ _).trans h)
  have ha : t ^ (-(2-s)) * t ^ 2 = t ^ s := by
    have htwo : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_two t).symm
    rw [htwo,←Real.rpow_add hp]
    ring_nf
  apply le_add_of_nonneg_of_le (by positivity)
  convert (mul_le_mul_of_nonneg_right ht'.le (sq_nonneg t)) using 1
  rw [mul_assoc, mul_comm |A|, ← mul_assoc, ha]

def ordPair (s : ℝ) (p : Z d × Z d) := ordered s p.1 p.2

theorem ord_meas (s : ℝ) : Measurable (ordPair (d := d) s) := by
  unfold ordPair ordered
  apply Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd).norm
    (measurable_snd.comp measurable_fst).norm) _ measurable_const
  fun_prop

theorem ordered_to_pair (s : ℝ) (p : Z d × Z d) :
    ‖p.1.1 - p.2.1‖ ^ (-s) ≤ ordPair s p + ordPair s (Prod.swap p) := by
  unfold ordPair
  rcases le_total ‖p.2.2‖ ‖p.1.2‖ with h|h
  · apply le_add_of_le_of_nonneg _ (ordered_nonneg _ _ _)
    rw [ordered,ite_eq_left h]
  · apply le_add_of_nonneg_of_le (ordered_nonneg _ _ _)
    change _ ≤ ordered s p.2 p.1
    rw [ordered,ite_eq_left h,norm_sub_rev]

theorem uniform_attractive (hs : 0 < s) (hd : s < (d : ℝ)) (hs2 : s < 2)
    (hM : M ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ (ν : Measure (Z d)) [IsProbabilityMeasure ν], ν ≤ M • volume →
      Integrable (fun z => ‖z.2‖ ^ 2) ν →
      Integrable (fun p : Z d × Z d => ‖p.1.1 - p.2.1‖ ^ (-s)) (ν.prod ν) ∧
      (∫ p, ‖p.1.1 - p.2.1‖ ^ (-s) ∂ν.prod ν) ≤ C + ε * ∫ z, ‖z.2‖ ^ 2 ∂ν := by
  obtain ⟨C,hC⟩ := small_power hs.le hs2 (1+M.toReal*normC d s) (half_pos he)
  refine ⟨2 * C,?_⟩
  intro ν hν hμ hi
  have hb := ordered_integral hs hd hμ hM
  have hle (z : Z d) : (∫ y, ordered s z y ∂ν) ≤ C + ε/2 * ‖z.2‖ ^ 2 :=
    (hb z).2.trans (hC _ (norm_nonneg _))
  have hmeas := (ord_meas (d := d) s).aestronglyMeasurable (μ := ν.prod ν)
  have hbnd : Integrable (fun z => C + ε/2 * ‖z.2‖ ^ 2) ν :=
    (integrable_const _).add (hi.const_mul _)
  have hj : Integrable (ordPair s) (ν.prod ν) := by
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun z => (hb z).1,?_⟩
    refine hbnd.mono' hmeas.norm.integral_prod_right' (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simpa only [ordPair,Real.norm_of_nonneg (ordered_nonneg _ _ _)] using hle z
  have hcost : (∫ p, ordPair s p ∂ν.prod ν) ≤ C + ε/2 * ∫ z, ‖z.2‖ ^ 2 ∂ν := by
    rw [integral_prod _ hj]
    apply (integral_mono hj.integral_prod_left hbnd hle).trans_eq
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
  have hpos : Integrable (fun p => ordPair s p + ordPair s (Prod.swap p)) (ν.prod ν) :=
    hj.add hj.swap
  have hprod : Integrable (fun p : Z d × Z d => ‖p.1.1-p.2.1‖ ^ (-s)) (ν.prod ν) := by
    refine hpos.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact ordered_to_pair _ _
  refine ⟨hprod,(integral_mono hprod hpos (ordered_to_pair s)).trans ?_⟩
  have hj' : Integrable (fun p => ordPair s (Prod.swap p)) (ν.prod ν) := hj.swap
  rw [integral_add hj hj',integral_prod_swap]
  linarith

theorem kinetic_uniform (hs : 0 < s) (hd : s < (d : ℝ)) (hs2 : s < 2)
    (hM : M ≠ ∞) (B c : ℝ) :
    ∃ C : ℝ, ∀ (ν : Measure (Z d)) [IsProbabilityMeasure ν], ν ≤ M • volume →
      Integrable (fun z => ‖z.2‖ ^ 2) ν →
      ((∫ z, ‖z.2‖ ^ 2 ∂ν) + c/s * (∫ p, ‖p.1.1-p.2.1‖ ^ (-s) ∂ν.prod ν))/2 ≤ B →
      (∫ z, ‖z.2‖ ^ 2 ∂ν) ≤ C := by
  let D := 1 + |c/s|
  have hp : 0 < D := by unfold D; positivity
  obtain ⟨C,hC⟩ := uniform_attractive hs hd hs2 hM (show 0 < 1 / (2*D) by positivity)
  refine ⟨4*B + 2*D*C,?_⟩
  intro ν _ hν hi h
  let U := ∫ p, ‖p.1.1-p.2.1‖ ^ (-s) ∂ν.prod ν
  let Ekin := ∫ z, ‖z.2‖ ^ 2 ∂ν
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  have h1 : (-D) * U ≤ c/s * U :=
    mul_le_mul_of_nonneg_right (by unfold D; linarith [neg_le_abs (c/s)]) hU
  have h2 : D * U ≤ D * C + Ekin / 2 := by
    apply (mul_le_mul_of_nonneg_left (hC ν hν hi).2 hp.le).trans_eq
    change D * (C + 1 / (2*D) * Ekin) = _
    field_simp
  change (Ekin + c/s * U)/2 ≤ B at h
  change Ekin ≤ _
  linarith

end KineticRiesz.Impl.LaneA.Attractive
