module
public import KineticRiesz.Pro.MainCRows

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

theorem projected_row_bound {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {V : E → E → ℝ} (hV : StronglyMeasurable (Function.uncurry V)) (x : E)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    (h2 : eLpNorm (Function.uncurry V) 2 (μ.prod μ) ≤ ENNReal.ofReal L)
    (hrow : eLpNorm (V x) 2 μ + eLpNorm (fun y => V y x) 2 μ ≤ ENNReal.ofReal (L * W)) :
    eLpNorm (recenter μ V x) 2 μ + eLpNorm (fun y => recenter μ V y x) 2 μ ≤
      ENNReal.ofReal (1+W) * ENNReal.ofReal (4*L) := by
  obtain ⟨h₁,h₂⟩ := recenter_rows (μ := μ) hV x
  refine (add_le_add h₁ h₂).trans ?_
  let A := ENNReal.ofReal (L*W)
  let B := ENNReal.ofReal L
  refine le_trans (b := 2*A+2*B+(2*A+2*B)) ?_ ?_
  · exact add_le_add (add_le_add (mul_le_mul_right ((le_add_right le_rfl).trans hrow) 2)
      (mul_le_mul_right h2 2)) (add_le_add
      (mul_le_mul_right ((le_add_left le_rfl).trans hrow) 2) (mul_le_mul_right h2 2))
  unfold A B
  rw [ENNReal.ofReal_add zero_le_one hW,ENNReal.ofReal_mul hL,ENNReal.ofReal_mul (by norm_num)]
  norm_num
  exact le_of_eq (by ring)

theorem WindowBounds.rows_project {e c₀ l : ℝ} {Cp : ℝ → ℝ}
    (hQ : WindowBounds K χ ψ f a T N e c₀ r R b l h C Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) [IsProbabilityMeasure (densMeas (f t))]
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ)
      (B K χ ψ f a r b l h (inRange1 N c₀ r) Q)) (x : Phase d) (ha : 0 ≤ a t x) :
    let U := B K χ ψ f a r b l h (inRange1 N c₀ r) Q
    let P := project (fun v => densMeas (f v)) U
    let μ := densMeas (f t)
    eLpNorm (fun y => P (t,x,y)) 2 μ + eLpNorm (fun y => P (t,y,x)) 2 μ ≤
      ENNReal.ofReal (1+regSigma b (a t) x) * ENNReal.ofReal (4*(|C| * r^xStar e * Real.sqrt h)) := by
  intro U P μ
  have hr := hQ.hr
  have hb := hQ.hl.trans_le hQ.hlb
  have hs : 0 ≤ regSigma b (a t) x := by unfold regSigma; positivity
  have hm : Continuous (fun q => U (t,q)) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  refine projected_row_bound (μ := μ) (V := fun x y => U (t,x,y)) hm.stronglyMeasurable x
    hs (by positivity) ?_ ?_
  · refine ((le_add_right le_rfl).trans (hQ.B2 t ht)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_abs_self _
  · refine (hQ.rows t ht x).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold regSigma
    rw [mul_right_comm C, mul_right_comm (C * _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)) hs

#print axioms WindowBounds.rows_project
end KineticRiesz.Pro.MainC
