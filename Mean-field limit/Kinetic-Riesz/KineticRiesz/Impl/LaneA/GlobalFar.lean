module
public import KineticRiesz.Impl.LaneA.GlobalSplit
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneD.X7gCut
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

variable {c r : ℝ}

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

variable {u Δ W : ℝ}
open KineticRiesz.Impl.LaneK.X7gGP4c
open KineticRiesz.Impl.LaneI.X7gGP5b
open KineticRiesz.Impl.LaneI.X7gGP5d


variable {G₀ : Set (Z d)} {v : E d} {z₀ : Z d}
theorem coef_pos (d : ℕ) (s M C : ℝ) (hc : 1 ≤ C) :
    0 ≤ ballCoef d s M C :=
  mul_nonneg ((zero_le_one.trans hc).trans (le_max_left _ _)) ENNReal.toReal_nonneg

theorem FlowData.sweep_low (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hI : Icc u (u+Δ) ⊆ Icc 0 S)
    (hΔ : 0 ≤ Δ) (hA : 2 ≤ A)
    (hstop : ∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2)
    (hg : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - v‖ < 4) (z₀ : Z d) :
    (∫⁻ z in G₀, sweep s Φ u Δ z₀ z ∂μ₀) ≤
      ENNReal.ofReal ((ballCoef d s M C * 2^d+1)*Δ) := by
  let _ := h.prob
  have hp := coef_pos d s M C h.cc
  have hh := h.sweep_near hs hd hI hΔ (by norm_num : (1:ℝ) ≤ 2) hA hstop ha
    (v:=v) (G₀:=G₀) (by rw [show (2:ℝ)*2 = 4 by norm_num]; exact hg) zero_lt_one z₀
  rw [min_eq_left hA,Real.one_rpow,mul_one] at hh
  have hk (y : E d) : Kfar s 1 y ≤ 1 := by
    rw [Kfar,indicator_far_eq zero_lt_one]
    split
    · rename_i hy
      exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
    · simp
  rw [h.sweep_split hI 1]
  have hfar : (∫⁻ z in G₀, ∫⁻ t in Icc u (u+Δ), Kfar s 1 (sep Φ t (z,z₀)) ∂volume ∂μ₀)
      ≤ ENNReal.ofReal Δ := by
    apply (lintegral_mono fun z => lintegral_mono fun t => hk (sep Φ t (z,z₀))).trans
    rw [setLIntegral_const,setLIntegral_const,Real.volume_Icc,add_sub_cancel_left,one_mul]
    exact (mul_le_mul' le_rfl (prob_le_one (μ:=μ₀) (s:=G₀))).trans_eq (mul_one _)
  apply (add_le_add hh hfar).trans
  rw [← ENNReal.ofReal_add (by positivity) hΔ]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem FlowData.sweep_far (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hI : Icc u (u+Δ) ⊆ Icc 0 S) (hΔ : 0 ≤ Δ)
    (hW : 4 ≤ W) (hR : 0 < R) (hD : (∫ z, ‖V Φ u z‖ ^ 2 ∂μ₀) ≤ D)
    (hstop : ∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (hm : MeasurableSet G₀)
    (hg : ∀ z ∈ G₀,W ≤ min ‖V Φ u z‖ ‖V Φ u z - V Φ u z₀‖) :
    (∫⁻ z in G₀, ∫⁻ t in Icc u (u+Δ), Kfar s R (sep Φ t (z,z₀)) ∂volume ∂μ₀) ≤
      ENNReal.ofReal (4 * |D| * ((s+1)/s) * (W ^ (-3:ℝ) * R ^ (-s))) := by
  have hmass := h.mass (hI (left_mem_Icc.mpr (by linarith))) (hD.trans (le_abs_self _))
    (by linarith : 0<W) hm (fun z hz => (le_min_iff.mp (hg _ hz)).1)
  apply (setLIntegral_mono' hm (fun z hz => h.far_one hs hI hstop (by linarith : 2 < W)
    ((le_min_iff.mp (hg _ hz)).2) hR)).trans
  rw [setLIntegral_const,mul_comm]
  apply (mul_le_mul' hmass le_rfl).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (far_real hs hW hR.le)

end KineticRiesz.Impl.LaneA.WeakEnvelope
