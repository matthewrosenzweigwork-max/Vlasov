module
public import KineticRiesz.Pro.ClassWidth

/-! The logarithmic cost for a marginal with repeated grids is O(n^θ). -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


open Module

def noisyRatio (d n N k : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  projectCost d n N k N (jitScale n θ) * ((ENNReal.ofReal (trimScale n/2))^k)⁻¹

def ratioConst (d k : ℕ) : ℝ :=
  Real.exp 2 * (volume (ball (0 : Config d k) 1)).toReal⁻¹ * 2^k

lemma ratio_eq (d n N k : ℕ) (θ : ℝ) :
    (noisyRatio d n N k θ).toReal =
    ratioConst d k * (n:ℝ) ^ (2 * (k:ℝ)) *
      ((width d n N k N (jitScale n θ))⁻¹) ^ finrank ℝ (Config d k) := by
  have ht : 0 < jitScale n θ := by unfold jitScale; positivity
  have hu : 0 ≤ trimScale n/2 := by unfold trimScale; positivity
  rw [noisyRatio, projectCost, Measure.addHaar_ball_of_pos _ _ (width_pos ht),
    ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (pow_nonneg (width_pos ht).le _),Real.rpow_mul_natCast
      (Nat.cast_nonneg _),Real.rpow_two]
  unfold ratioConst trimScale
  simp only [div_eq_mul_inv,mul_inv_rev, ← inv_pow,inv_inv,mul_pow]
  ring

theorem noisy_rate {B : ℝ} (hB : 0 < B) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hN : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (nG N:ℝ)^B) (hθ : 0 < θ) (d k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop,
      ENNReal.ofReal (Real.log (noisyRatio d (nG N) N k θ).toReal) ≤
      ENNReal.ofReal (D * (nG N:ℝ)^θ) := by
  let D := finrank ℝ (Config d k)
  refine ⟨1+D*2, by positivity, ?_⟩
  filter_upwards [width_rate hB hn hN hθ d k,hn.eventually
    (ev_mul_rpow_le_exp hθ one_pos (ratioConst d k) (2*k))] with N hW hL
  apply ENNReal.ofReal_le_ofReal
  rcases (ENNReal.toReal_nonneg (a := noisyRatio d (nG N) N k θ)).eq_or_lt with hz|hz
  · rw [← hz,Real.log_zero]; positivity
  refine (Real.log_le_iff_le_exp hz).2 ?_
  rw [ratio_eq,add_mul,Real.exp_add,mul_assoc (D:ℝ),Real.exp_nat_mul]
  have hw : 0 < width d (nG N) N k N (jitScale (nG N) θ) :=
    width_pos (by unfold jitScale; positivity)
  exact mul_le_mul hL (pow_le_pow_left₀ (by positivity) hW D)
    (by positivity) (Real.exp_pos _).le

def normalCost (μ : Phase d → ℝ) (n k : ℕ) :=
  ENNReal.ofReal (Real.log (((ENNReal.ofReal (massKept μ (trimScale n))⁻¹)^k).toReal))

lemma normal_limit (hb : BumpWith q hq c h μ)
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop) (k : ℕ) :
    Tendsto (fun N => normalCost μ (nG N) k) atTop (𝓝 0) := by
  have hm := trim_limit hb hn
  have h := ((hm.inv₀ one_ne_zero).pow k).log (by simp)
  rw [inv_one,one_pow,Real.log_one] at h
  have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [ENNReal.ofReal_zero] at hl
  apply hl.congr'
  filter_upwards [hm.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with N hN
  simp only [Function.comp,normalCost]
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]

end KineticRiesz.Pro.Class
