module
public import KineticRiesz.Pro.MainCMidMaterial
public import KineticRiesz.Pro.MainCMidJac
public import KineticRiesz.Pro.MainPScore

/-! Pointwise bound for the difference of shifted and unshifted forces.
Keeping the minimum matters on rays with large velocity shifts. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid


def mark (r : ℝ) (v : Pos d) : ℝ := if ‖v‖ ≤ 2*r then 1 else 0

theorem kr_delta {F : Pos d → Pos d} {A C m : ℝ} (hdif : Differentiable ℝ F)
    (hF : ∀ v, ‖F v‖ ≤ A * r ^ (-α) ∧ ‖fderiv ℝ F v‖ ≤ A * r ^ (-(α + 1)) ∧
      ((‖v‖ < r/2 ∨ 2*r < ‖v‖) → F v = 0 ∧ fderiv ℝ F v = 0))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 < h) (hm : 0 ≤ m)
    (v y : Pos d) (hvy : ‖v-y‖ ≤ C * h * m) :
    ‖F v - F y‖ ≤ A * r ^ (-α) * (2+C) * min 1 (h/r*m) * (mark r v + mark r y) := by
  have hx : ‖F v - F y‖ ≤ A * r ^ (-α) * (2+C) * min 1 (h/r*m) := by
    rcases le_total 1 (h/r*m) with h₁|h₁
    · rw [min_eq_left h₁,mul_one]
      refine (norm_sub_le _ _).trans ((add_le_add (hF v).1 (hF y).1).trans ?_)
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC) (by positivity)
    · rw [min_eq_right h₁]
      have hz := norm_sub_le_of_fderiv_bound hdif (fun v => (hF v).2.1) v y
      refine hz.trans ((mul_le_mul_of_nonneg_left hvy (by positivity)).trans ?_)
      have he : r ^ (-(α+1)) = r ^ (-α) / r := by
        rw [neg_add,Real.rpow_add hr,Real.rpow_neg_one,div_eq_mul_inv]
      rw [he]
      calc
        _ = A * r ^ (-α) * C * (h / r * m) := by ring
        _ ≤ _ := by gcongr; linarith
  unfold mark
  split_ifs with hv hy hy
  · exact hx.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  · simpa only [add_zero,mul_one] using hx
  · simpa only [zero_add,mul_one] using hx
  · rw [(hF v).2.2 (Or.inr (lt_of_not_ge hv)) |>.1,
      (hF y).2.2 (Or.inr (lt_of_not_ge hy)) |>.1]
    simp

variable {C A : ℝ}
theorem x_distance (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t)
    (hD : ∀ z, HasFDerivAt (flowAt Zf u t) (fderiv ℝ (flowAt Zf u t) z) z)
    (z : Phase d) (U : Pos d) :
    ‖(flowAt Zf u t (z.1,z.2-U)).1 - (flowAt Zf u t z).1‖ ≤ C * h * ‖U‖ := by
  let F := fun v => (flowAt Zf u t (z.1,v)).1
  have hd (v) : HasFDerivAt F (velJacAt Zf u t (z.1,v)) v := velJac_hasFDerivAt (hD _)
  have hB (v) : ‖fderiv ℝ F v‖ ≤ C * h := by
    rw [(hd v).fderiv]
    exact (hj.2 t ht h hh u hu (z.1,v) 0).2.1
  have hL := norm_sub_le_of_fderiv_bound (fun v => (hd v).differentiableAt) hB (z.2-U) z.2
  rw [sub_sub_cancel_left,norm_neg] at hL
  exact hL

theorem hit_distance (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t)
    (hD : ∀ z, HasFDerivAt (flowAt Zf u t) (fderiv ℝ (flowAt Zf u t) z) z)
    (I : Finset (Fin N)) (z : Config d N) (i j : Fin N) :
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf I z i j t
    let F := fun kind => hitDiff K χ r₀ M δ H α f Zf I kind z i j t u
    ‖F (Sum.inr (Sum.inl 1)) - F (Sum.inl ())‖ ≤ C * h * (‖U i j‖ + ‖U j i‖) := by
  intro U F
  simp only [F,hitDiff,Xtilde,one_smul]
  rw [sub_sub_sub_comm,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (x_distance hj ht hh hu hD (z i) (U i j))
    (x_distance hj ht hh hu hD (z j) (U j i)))

theorem direction_gap (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t) (hut : u < t) (z : Config d N) (i j : Fin N) :
    let U := fun y => Ushift K χ r₀ M δ H α f Zf Finset.univ y i j t
    let V := Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let B := Bfield K χ r₀ M δ H α f Zf Finset.univ z i j t t
    let v := DeltaK K (f t) z
    let D := ∑ k, vDeriv U z k (v k)
    ‖flowDir K χ r₀ M δ H α f Zf i j t z u + stateDir K χ r₀ M δ H α f Zf i j t z u -
        (posJac Zf u t (z i) (U z) + velJacAt Zf u t (z i) V)‖ ≤
      C * h * ‖U z‖ ^ 2 + C * h ^ 2 * ‖U z‖ * ‖V‖ + C * (t-u) * (‖v i-B‖ + ‖D‖) := by
  intro U V B v D
  have he : u ∈ Icc (max (t-(t-u)) 0) t :=
    ⟨max_le (by linarith) ((le_max_right _ _).trans hu.1),hu.2⟩
  have hq : t-u ≤ h := by linarith [hu.1,le_max_left (t-h) 0]
  have hc := hj.1
  have hp := sub_pos.mpr hut
  refine (direction_le (K:=K) (χ:=χ) (r₀:=r₀) (M:=M) (δ:=δ) (H:=H) (α:=α) (f:=f)
    hj ht hp he z i j).trans ?_
  dsimp only
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hc.le) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hq _) hc.le) (norm_nonneg _))
      (norm_nonneg _))) le_rfl

#print axioms direction_gap
#print axioms kr_delta
#print axioms hit_distance
end Mid
end KineticRiesz.Pro.MainC
