module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCMeasA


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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem unscale_window {h r C e : ℝ} {X Y : ℝ≥0∞} (hh : 0 < h) (hr : 0 < r)
    (hB : X + ENNReal.ofReal h * Y ≤ ENNReal.ofReal (C * r^xStar e * Real.sqrt h)) :
    4 * Y ≤ ENNReal.ofReal (4 * (|C| * r^xStar e / Real.sqrt h)) := by
  have hS := Real.sqrt_pos.mpr hh
  have h0 : ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * Y) = Y := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hh.ne',
      ENNReal.ofReal_one,one_mul]
  have hy : Y ≤ ENNReal.ofReal h⁻¹ * ENNReal.ofReal (C * r^xStar e * Real.sqrt h) := by
    rw [← h0]
    exact mul_le_mul_right ((le_add_left le_rfl).trans hB) _
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (hy.trans ?_) _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, div_le_div_iff₀ hh hS,mul_assoc,Real.mul_self_sqrt hh.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hh.le

theorem proj_window {M r h C e : ℝ} (μ : ℝ → Measure (Phase d))
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) [IsProbabilityMeasure (μ t)]
    (hm : Measurable fun z => U (t,z))
    (hM : ∀ x y, |U (t,x,y)| ≤ M) (hh : 0 < h) (hr : 0 < r)
    {X : ℝ≥0∞} (h2 : X + ENNReal.ofReal h * eLpNorm (fun z => U (t,z)) 2
      ((μ t).prod (μ t)) ≤ ENNReal.ofReal (C * r^xStar e * Real.sqrt h)) :
    IsCentered (μ t) (μ t) (fun x y => project μ U (t,x,y)) ∧
    eLpNorm (Function.uncurry (fun x y => project μ U (t,x,y))) 2 ((μ t).prod (μ t)) ≤
      ENNReal.ofReal (4 * (|C| * r^xStar e / Real.sqrt h)) := by
  let W := fun x y => U (t,x,y)
  have hsm : StronglyMeasurable (Function.uncurry W) := hm.stronglyMeasurable
  exact ⟨(recenter_props (μ := μ t) (T := W) hsm M hM).2.2,
    (recenter_square (μ := μ t) (V := W) hsm).trans (unscale_window hh hr h2)⟩

theorem slice_meas_A {V : ℝ × Phase d × Phase d → ℝ}
    (ht : t ∈ Icc (0:ℝ) T)
    (hm : Measurable (fun p : ℝ × Phase d × Phase d =>
        V (projIcc 0 (T:ℝ) T.2 p.1,p.2))) :
    Measurable (fun z => V (t,z)) := by
  have hm' : Measurable (fun z : Phase d × Phase d => V (projIcc 0 (T:ℝ) T.2 t,z)) :=
    hm.comp (by fun_prop : Measurable fun z : Phase d × Phase d => (t,z))
  have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  rw [hπ] at hm'
  exact hm'

theorem slice_bound_A (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {l C : ℝ} {Cp : ℝ → ℝ} (_hN : 2 ≤ N)
    (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) :
    let V := A K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
    ∃ M : ℝ, ∀ x y, |V (t,x,y)| ≤ M := by
  intro V
  have hb := hQ.hl.trans_le hQ.hlb
  obtain ⟨M,_,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hQ.hr1 hQ.hb1 hQ.hl (inRange1 N c₀ r)
  exact ⟨(M:ℝ),fun x y => (pairBA_bound (K := K) (χ := χ) (ψ := ψ) (f := f) (a := aAt a₀ Z)
    (r := r) (b := b) (lam := l) (c := inRange1 N c₀ r) (M := M) hQ.hh ht
    (fun u hu => (hGL u hu).1) Q (x,y)).2⟩

theorem projected_A_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {l C : ℝ} {Cp : ℝ → ℝ} (hN : 2 ≤ N)
    (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) :
    let V := A K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
    let μ := fun t => densMeas (f t)
    let W := fun x y => project μ V (t,x,y)
    IsCentered (μ t) (μ t) W ∧
    eLpNorm (Function.uncurry W) 2 ((μ t).prod (μ t)) ≤
      ENNReal.ofReal (4 * (|C| * r^xStar e / Real.sqrt h)) := by
  intro V μ W
  have hμ : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hm' := slice_meas_A (V := V) ht (meas_A hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ)
  obtain ⟨M,hM⟩ := slice_bound_A hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ ht
  exact proj_window (M := (M:ℝ)) (C := C) (e := e) μ V t hm' hM hQ.hh hQ.hr (hQ.B2 t ht)

theorem decay_A {h₀ : ℝ} (hh₀ : 0 < h₀) (hr : 0 < r) (C : ℝ) (a' e : ℝ) :
    4 * (|C| * r^xStar e / Real.sqrt (h₀ * r ^ a')) =
      (4*|C| / Real.sqrt h₀) * r ^ (xStar e - a'/2) := by
  rw [Real.sqrt_mul hh₀.le, Real.sqrt_eq_rpow (r ^ a'),← Real.rpow_mul hr.le,
    show a' * (1/2) = a'/2 by ring,Real.rpow_sub hr]
  ring

#print axioms projected_A_bound
#print axioms decay_A
end KineticRiesz.Pro.MainC
