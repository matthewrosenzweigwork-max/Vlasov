module
public import KineticRiesz.Impl.LaneA.WeakYoung
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {s p q M : ℝ} {d : ℕ}
variable {u v : E d → ℝ} {μ ν : Measure (E d)}

def ofRho (u : E d → ℝ) : Measure (E d) := volume.withDensity (fun x => ENNReal.ofReal (u x))

def rnorm (p : ℝ) (u : E d → ℝ) := (eLpNorm u (ENNReal.ofReal p) volume).toReal

theorem rho_mass [IsProbabilityMeasure μ] (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x)
    (hm : μ = ofRho u) : Integrable u ∧ (∫ x, u x) = 1 := by
  have hi : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
  have he : (∫ _, (1:ℝ) ∂μ) = 1 := by simp
  unfold ofRho at hm
  rw [hm,integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [hm,integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [ENNReal.toReal_ofReal (h0 _),smul_eq_mul,mul_one] at hi he
  exact ⟨hi,he⟩

theorem normalized [IsProbabilityMeasure μ] (hp : 0 < p) (hM : 0 < M)
    (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (hm : μ = ofRho u)
    (hL : MemLp u (ENNReal.ofReal p) volume) (hSM : rnorm p u ≤ M) : Normalized p M u := by
  obtain ⟨hi,he⟩ := rho_mass hu h0 hm
  have hn := hL.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  have hl := hL.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg (h0 _)] at hn hl
  have ha : 0 ≤ ∫ x, u x ^ p := integral_nonneg fun x => Real.rpow_nonneg (h0 x) _
  unfold rnorm at hSM
  rw [hl,ENNReal.toReal_ofReal (Real.rpow_nonneg ha _)] at hSM
  have hA := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hSM hp.le
  rw [Real.rpow_inv_rpow ha hp.ne'] at hA
  have hb : bfun p M u = fun x => (u x)^p / M^p := by
    funext x
    exact Real.div_rpow (h0 _) hM.le p
  refine ⟨h0,hu,hi,he,by rw [hb]; exact hn.div_const _,?_⟩
  rw [hb,integral_div]
  exact (div_le_one (Real.rpow_pos_of_pos hM _)).mpr hA

def cap (s : ℝ) (x : E d × E d) := hazard s (x.1 - x.2)

def bump (s : ℝ) (ν : Measure (E d)) (x : E d) := ∫ y, hazard s (x - y) ∂ν

theorem bump_nn (s : ℝ) (ν : Measure (E d)) (x : E d) : 0 ≤ bump s ν x :=
  integral_nonneg fun _ => hazard_nonneg s _

theorem hazard_prod (hs : 0 ≤ s) (hq : 1 ≤ q)
    (he : (p-1)*(q-1) = 1-p/2) (hd : (s+2)*q < d) (hM : 0 < M)
    (hu : Normalized p M u) (hv : Normalized p M v) (hm : μ = ofRho u) (hn : ν = ofRho v) :
    Integrable (cap s) (μ.prod ν) ∧
    (∫ z, cap s z ∂μ.prod ν) ≤ 2 + M^2 * loss d s q := by
  obtain ⟨hi,hc⟩ := hazard_twice hs hq he hd hM hu hv
  let r := fun z : E d × E d => ENNReal.ofReal (u z.1) * ENNReal.ofReal (v z.2)
  have hm' : μ.prod ν = (eprod d).withDensity r := by
    rw [hm,hn]; exact prod_withDensity hu.reg.ennreal_ofReal hv.reg.ennreal_ofReal
  have hr : Measurable r := (hu.reg.ennreal_ofReal.comp measurable_fst).mul
    (hv.reg.ennreal_ofReal.comp measurable_snd)
  have ht : ∀ᵐ z ∂eprod d, r z < ⊤ := ae_of_all _ fun z =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hr' (z : E d × E d) : (r z).toReal • cap s z = hazard s (z.1-z.2) * twice u v z := by
    simp only [r,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu.nn _),
      ENNReal.toReal_ofReal (hv.nn _),smul_eq_mul,cap,twice,mul_comm]
  rw [hm',integrable_withDensity_iff_integrable_smul' hr ht,
    integral_withDensity_eq_integral_toReal_smul hr ht]
  simp only [hr']
  exact ⟨hi,hc⟩

theorem hazard_cost [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hs : 0 ≤ s)
    (hq : 1 ≤ q) (he : (p-1)*(q-1) = 1-p/2) (hd : (s+2)*q < d) (hM : 0 < M)
    (hu : Normalized p M u) (hv : Normalized p M v) (hm : μ = ofRho u) (hn : ν = ofRho v) :
    (∀ᵐ x ∂μ, Integrable (fun y => hazard s (x-y)) ν) ∧
    Integrable (bump s ν) μ ∧ (∫ x,bump s ν x ∂μ) ≤ 2 + M^2 * loss d s q := by
  obtain ⟨hi,hc⟩ := hazard_prod hs hq he hd hM hu hv hm hn
  rw [integral_prod _ hi] at hc
  exact ⟨hi.prod_right_ae,hi.integral_prod_left,hc⟩

def boundedKernel (s D : ℝ) (K : E d → E d) : Prop :=
  0 ≤ D ∧ ∀ x : E d, x ≠ 0 → ‖K x‖ ≤ D * hazard s x ∧
    ∀ y : E d, y ≠ 0 → ‖K y - K x‖ ≤ D * (hazard s x + hazard s y) * ‖y-x‖

def represents (K G : E d → E d) (ν : Measure (E d)) (x : E d) : Prop :=
  Integrable (fun y => K (x-y)) ν ∧ G x = ∫ y,K (x-y) ∂ν

def safe (s : ℝ) (K G : E d → E d) (ν : Measure (E d)) : Set (E d) :=
  {x | Integrable (fun y => hazard s (x-y)) ν ∧ represents K G ν x}

variable {D : ℝ} {K G : E d → E d} {x z : E d}
theorem safe_size [NullSingletonClass ν] (hK : boundedKernel s D K)
    (hx : x ∈ safe s K G ν) : ‖G x‖ ≤ D * bump s ν x := by
  rw [hx.2.2,bump,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae hx.2.1.norm (hx.1.const_mul D)
  filter_upwards [ν.ae_ne x] with y hy
  exact (hK.2 _ (sub_ne_zero.mpr hy.symm)).1

theorem safe_pair [NullSingletonClass ν] (hK : boundedKernel s D K)
    (hx : x ∈ safe s K G ν) (hz : z ∈ safe s K G ν) :
    dist (G x) (G z) ≤ (D * bump s ν x + D * bump s ν z) * dist x z := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,hx.2.2,hz.2.2,← integral_sub hx.2.1 hz.2.1,
    ← mul_add,bump,bump,← integral_add hx.1 hz.1,← integral_const_mul,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hx.2.1.sub hz.2.1).norm (((hx.1.add hz.1).const_mul D).mul_const _)
  filter_upwards [ν.ae_ne x,ν.ae_ne z] with y hy hz'
  have h := (hK.2 _ (sub_ne_zero.mpr hz'.symm)).2 _ (sub_ne_zero.mpr hy.symm)
  rw [sub_sub_sub_cancel_right,add_comm] at h
  exact h

theorem normalized_bound [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (hm : μ = ofRho u)
    (hSM : ∀ x, u x ≤ M) : Normalized p M u := by
  obtain ⟨hi,he⟩ := rho_mass hu h0 hm
  have hm' : 0 < M := zero_lt_one.trans_le hM
  have hm1 : Measurable (bfun p M u) := (hu.div_const M).pow_const _
  have hle (x : E d) : bfun p M u x ≤ u x := by
    have hx : u x / M ≤ 1 := (div_le_one hm').mpr (hSM x)
    have hu' := div_nonneg (h0 x) hm'.le
    exact (Real.rpow_le_rpow_of_exponent_ge' hu' hx zero_le_one hp).trans
      (by rw [Real.rpow_one]; exact div_le_self (h0 x) hM)
  have hbi : Integrable (bfun p M u) := by
    apply hi.mono' hm1.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ bfun p M u x from
      Real.rpow_nonneg (div_nonneg (h0 x) hm'.le) p)]
    exact hle x
  exact ⟨h0,hu,hi,he,hbi,(integral_mono hbi hi hle).trans_eq he⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
