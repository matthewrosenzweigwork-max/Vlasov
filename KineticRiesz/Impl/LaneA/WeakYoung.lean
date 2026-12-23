module
public import KineticRiesz.Impl.LaneA.WeakKernel
public import KineticRiesz.Impl.LaneA.Attractive
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.Prod
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {s p q k f g : ℝ} {d : ℕ}

theorem exponents (hs : 0 ≤ s) (hd : s+2 < d) (hp : 1 < p) (hp2 : p ≤ 2)
    (hp0 : 2 * (d : ℝ) / (2 * d - s - 2) < p) :
    ∃ q : ℝ, 1 ≤ q ∧ (p-1)*(q-1) = 1-p/2 ∧ (s+2)*q < d := by
  have hp' : 0 < 2 * p - 2 := by linarith
  refine ⟨p / (2 * p - 2), (le_div_iff₀ hp').mpr (by linarith), ?_, ?_⟩
  · field_simp; ring
  rw [← mul_div_assoc, div_lt_iff₀ hp']
  have ht := (div_lt_iff₀ (by linarith : 0 < 2 * (d : ℝ) - s - 2)).mp hp0
  linarith

theorem young_point (hq : 1 ≤ q)
    (he : (p-1)*(q-1) = 1-p/2) (hk : 0 ≤ k) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    k * (f * g) ≤ f ^ p * g ^ p + k ^ q * (f ^ p + g ^ p) := by
  have hfg := mul_nonneg hf hg
  have ha : 0 ≤ f ^ p * g ^ p := by positivity
  have hb : 0 ≤ k ^ q * (f ^ p + g ^ p) := by positivity
  by_cases hz : f*g = 0
  · rw [hz,mul_zero]; exact add_nonneg ha hb
  have hpos : 0 < f*g := hfg.lt_of_ne (Ne.symm hz)
  rcases le_total k ((f*g)^(p-1)) with h|h
  · apply (mul_le_mul_of_nonneg_right h hfg).trans
    rw [← Real.rpow_add_one hz, sub_add_cancel,Real.mul_rpow hf hg]
    exact le_add_of_nonneg_right hb
  have hk' := (Real.rpow_pos_of_pos hpos (p-1)).trans_le h
  have hq' := Real.rpow_le_rpow (Real.rpow_nonneg hfg _) h (sub_nonneg.mpr hq)
  rw [← Real.rpow_mul hfg,he] at hq'
  have hs : (f*g)^(p/2) ≤ f^p+g^p := by
    rw [Real.mul_rpow hf hg]
    have h1 : (f ^ (p/2)) ^ 2 = f ^ p := by
      rw [← Real.rpow_mul_natCast hf]; norm_num
    have h2 : (g ^ (p/2)) ^ 2 = g ^ p := by
      rw [← Real.rpow_mul_natCast hg]; norm_num
    nlinarith [sq_nonneg (f^(p/2)-g^(p/2))]
  apply le_add_of_nonneg_of_le ha
  calc
    _ = k * ((f*g)^(1-p/2) * (f*g)^(p/2)) := by
      rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one]
    _ ≤ k * (k ^ (q-1) * (f^p+g^p)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hq' hs (by positivity) (by positivity)) hk
    _ = _ := by rw [← mul_assoc,mul_comm k,← Real.rpow_add_one hk'.ne',sub_add_cancel]

theorem a_eq (s : ℝ) (x y : E d) : a s (x-y) = a s (y-x) := by
  by_cases h : ‖x-y‖ < 1
  · simp [a,mem_ball,dist_zero_right,h,norm_sub_rev y x]
  · simp [a,mem_ball,dist_zero_right,h,norm_sub_rev y x]

theorem a_pow (s : ℝ) (hq : 1 ≤ q) (x : E d) : a s x ^ q = a (s*q) x := by
  by_cases h : x ∈ ball 0 1
  · simp only [a,indicator_of_mem h,← Real.rpow_mul (norm_nonneg _),neg_mul]
  · simp only [a,indicator_of_notMem h,Real.zero_rpow (by linarith : q ≠ 0)]

theorem hazard_le (hs : 0 ≤ s) (x : E d) : hazard s x ≤ 2 + a (s+2) x := by
  by_cases h : x ∈ ball 0 1
  · unfold hazard a
    rw [indicator_of_mem h]
    linarith
  · have h' : 1 ≤ ‖x‖ := by simpa [mem_ball,dist_zero_right] using h
    have hh : ‖x‖ ^ (-(s+2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h' (by linarith)
    unfold hazard a
    rw [indicator_of_notMem h]
    linarith

abbrev eprod (d : ℕ) : Measure (E d × E d) := volume.prod volume

def twice (u v : E d → ℝ) (z : E d × E d) := u z.1 * v z.2
def couple (u v : E d → ℝ) (z : E d × E d) := u z.1 * v (z.2 - z.1)

theorem couple_int (u v : E d → ℝ) (hu : Integrable u) (hv : Integrable v) :
    Integrable (couple u v) (eprod d) ∧ (∫ z, couple u v z ∂eprod d) = (∫ x,u x) * ∫ y,v y := by
  have hm := measurePreserving_prod_sub (volume : Measure (E d)) volume
  have hh : Integrable (twice u v) (eprod d) := hu.mul_prod hv
  refine ⟨hm.integrable_comp_of_integrable hh,?_⟩
  have hi := integral_map hm.measurable.aemeasurable (f := twice u v)
    (by rw [hm.map_eq]; exact hh.aestronglyMeasurable)
  rw [hm.map_eq] at hi
  exact hi.symm.trans (integral_prod_mul u v)

theorem couple_symm (u v : E d → ℝ) (hu : Integrable u) (hv : Integrable v) :
    Integrable (fun z => couple u v z.swap) (eprod d) ∧
    (∫ z, couple u v z.swap ∂eprod d) = (∫ x,u x) * ∫ y,v y := by
  obtain ⟨hi,he⟩ := couple_int u v hu hv
  refine ⟨hi.swap,?_⟩
  exact (integral_prod_swap (couple u v)).trans he

def bfun (p M : ℝ) (u : E d → ℝ) (x : E d) := (u x / M) ^ p
theorem hazard_point (hs : 0 ≤ s) (hq : 1 ≤ q)
    (he : (p-1)*(q-1) = 1-p/2) {u v : E d → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) {M : ℝ} (hM : 0 < M) (z : E d × E d) :
    hazard s (z.1-z.2) * twice u v z ≤ 2 * twice u v z +
    M^2 * (twice (bfun p M u) (bfun p M v) z +
           couple (bfun p M u) (a ((s+2)*q)) z +
           couple (bfun p M v) (a ((s+2)*q)) z.swap) := by
  apply (mul_le_mul_of_nonneg_right (hazard_le hs _) (mul_nonneg (hu _) (hv _))).trans
  rw [add_mul]
  apply add_le_add_right
  have h := young_point hq he (a_nonneg (s+2) (z.1-z.2))
    (div_nonneg (hu z.1) hM.le) (div_nonneg (hv z.2) hM.le)
  rw [a_pow _ hq] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg M)).trans ?_)
  · field_simp; exact le_rfl
  · simp only [twice,bfun,couple,Prod.snd_swap,Prod.fst_swap,← a_eq _ z.1 z.2]
    exact le_of_eq (by ring)

structure Normalized (p M : ℝ) (u : E d → ℝ) : Prop where
  nn : ∀ x, 0 ≤ u x
  reg : Measurable u
  it : Integrable u
  one : (∫ x, u x) = 1
  bit : Integrable (bfun p M u)
  small : (∫ x,bfun p M u x) ≤ 1

def loss (d : ℕ) (s q : ℝ) := (1 + 2 * ∫ x : E d, a ((s+2)*q) x)

theorem loss_nn : 0 ≤ loss d s q :=
  add_nonneg zero_le_one (mul_nonneg (by norm_num) (integral_nonneg (a_nonneg _)))

theorem hazard_twice (hs : 0 ≤ s) (hq : 1 ≤ q)
    (he : (p-1)*(q-1) = 1-p/2) (hd : (s+2)*q < d) {u v : E d → ℝ}
    {M : ℝ} (hM : 0 < M) (hu : Normalized p M u) (hv : Normalized p M v) :
    Integrable (fun z : E d × E d => hazard s (z.1 - z.2) * twice u v z) (eprod d) ∧
    (∫ z, hazard s (z.1 - z.2) * twice u v z ∂eprod d) ≤ 2 + M^2 * loss d s q := by
  let A : E d → ℝ := a ((s+2)*q)
  have ha : Integrable A := a_int (mul_pos (by linarith) (by linarith)) hd
  obtain ⟨hu1,hu2⟩ := couple_int _ _ hu.bit ha
  obtain ⟨hv1,hv2⟩ := couple_symm _ _ hv.bit ha
  have huv : Integrable (twice u v) (eprod d) := hu.it.mul_prod hv.it
  have hb : Integrable (twice (bfun p M u) (bfun p M v)) (eprod d) := hu.bit.mul_prod hv.bit
  have hbig := (huv.const_mul (2 : ℝ)).add (((hb.add hu1).add hv1).const_mul (M^2))
  have hm : Measurable (fun z : E d × E d => hazard s (z.1 - z.2) * twice u v z) :=
    (measurable_const.add ((measurable_fst.sub measurable_snd).norm.pow_const (-(s+2)))).mul
      ((hu.reg.comp measurable_fst).mul (hv.reg.comp measurable_snd))
  have hle := hazard_point hs hq he hu.nn hv.nn hM
  have hi : Integrable (fun z : E d × E d => hazard s (z.1 - z.2) * twice u v z) (eprod d) := by
    apply hbig.mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (hazard_nonneg _ _) (show 0 ≤ twice u v z from mul_nonneg (hu.nn _) (hv.nn _)))]
    exact hle z
  refine ⟨hi,(integral_mono hi hbig hle).trans ?_⟩
  rw [integral_add' (huv.const_mul _) (((hb.add hu1).add hv1).const_mul _),integral_const_mul,
    integral_const_mul,integral_add' (hb.add hu1) hv1,integral_add' hb hu1,hu2,hv2]
  unfold twice eprod
  rw [integral_prod_mul,integral_prod_mul,hu.one,hv.one,mul_one,mul_one]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
  have hnn : 0 ≤ ∫ x, A x := integral_nonneg (a_nonneg _)
  have hv0 : 0 ≤ ∫ y, bfun p M v y := integral_nonneg fun y =>
    Real.rpow_nonneg (div_nonneg (hv.nn y) hM.le) p
  have hu3 := mul_le_of_le_one_left hv0 hu.small
  have hu4 := mul_le_of_le_one_left hnn hu.small
  have hv4 := mul_le_of_le_one_left hnn hv.small
  change _ ≤ 1 + 2 * ∫ x, A x
  linarith [hv.small]

end KineticRiesz.Impl.LaneA.WeakEnvelope
