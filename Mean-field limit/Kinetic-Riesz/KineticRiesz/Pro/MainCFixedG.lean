module
public import KineticRiesz.Pro.MainCFixedPath

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem lam_tendsto {e κ : ℝ} : Tendsto (fun n : ℕ => lam d e κ n r) atTop (𝓝 0) := by
  simpa only [lam, zero_mul] using tendsto_inv_atTop_nhds_zero_nat.mul_const (r ^ (1-alpha d e-κ))

theorem bb_eventually (e κ : ℝ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, bb d e κ n r = r ^ beta e := by
  have h : Tendsto (fun n : ℕ => lam d e κ n r ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)] using
      (lam_tendsto (d := d) (e := e) (κ := κ) (r := r)).rpow_const
        (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))
  exact (h.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hr (beta e)))).mono fun n hn =>
    max_eq_left hn.le

theorem cutoff_le_false (hχ : IsRadialCutoff χ) (l : ℝ) {a g : Phase d → ℝ} (x y : Phase d) :
    |pairG K χ ψ r b l c g a x y| ≤ |pairG K χ ψ r b 1 false g a x y| := by
  simp only [pairG, Bool.false_eq_true, ite_false, mul_one]
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (cutoffFactor_abs_le hχ c _) (abs_nonneg _)).trans
    (mul_one _).le

theorem cutoff_vanish (hχ : IsRadialCutoff χ)
    {a g : Phase d → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : 0 < b)
    {l : ℕ → ℝ} (hl : ∀ᶠ n in atTop, 0 < l n) (hl0 : Tendsto l atTop (𝓝 0))
    {p : ℕ → Phase d × Phase d} {x : Phase d × Phase d}
    (hp : Tendsto p atTop (𝓝 x)) (hx : x.1.2 ≠ x.2.2) (cut : ℕ → Bool) :
    ∀ᶠ n in atTop, pairG K χ ψ r b (l n) (cut n) g a (p n).1 (p n).2 =
      pairG K χ ψ r b 1 false g a (p n).1 (p n).2 := by
  have hsmall : Tendsto (fun n => 2*l n) atTop (𝓝 0) := by simpa using hl0.const_mul 2
  have hf : Continuous (fun p : Phase d × Phase d => p.1.2 - p.2.2) := by fun_prop
  have hbig := (hf.continuousAt.tendsto.comp hp).norm.const_mul b
  have hx' := mul_pos hb (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  filter_upwards [hl,hsmall.eventually_lt hbig hx'] with n hn hlt
  have hg : χ ((l n * (a (p n).1 + b)⁻¹)⁻¹ • ((p n).1.2 - (p n).2.2)) = 0 := by
    apply hχ.2.2.2.2
    have ha' := ha (p n).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_inv,inv_inv,mul_assoc,
      lt_inv_mul_iff₀ hn,mul_comm (l n)]
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha') (norm_nonneg _))
  simp only [pairG,hg,sub_zero,ite_self,Bool.false_eq_true,ite_false,mul_one]

#print axioms cutoff_vanish
end KineticRiesz.Pro.MainC
