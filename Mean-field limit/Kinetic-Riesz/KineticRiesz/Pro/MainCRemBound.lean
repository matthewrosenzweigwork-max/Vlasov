module
public import KineticRiesz.Pro.MainCRemConv
public import KineticRiesz.Pro.MainCRemMeas
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux


open Metric
theorem remPos_point {e : ℝ} {k : Pos d → Pos d} {S : Phase d → ℝ → Pos d}
    {A B C : ℝ} {s : Phase d → ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hr : 0 < r) (hh : 0 < h) {u : ℝ} (hu : u ∈ Icc (max (t-h) 0) t)
    (hk : ∀ z, ‖fderiv ℝ k z‖ ≤ A * r ^ (-(alpha d e + 1)))
    (hf : ∀ z, 2 * r < ‖z‖ → fderiv ℝ k z = 0)
    (hs : ∀ x, 0 ≤ s x) (hS : ∀ x, ‖S x u‖ ≤ B * s x)
    (hv : ∀ x v, ‖velJacAt Zf u t x v‖ ≤ C * |u-t| * ‖v‖)
    (x y : Phase d) (v : Pos d) :
    ‖remPos k S Zf h t x y v u‖ₑ ≤
      ENNReal.ofReal (A*B*C) * ENNReal.ofReal (r^(-alpha d e)) * ‖v‖ₑ *
      ((closedBall (0:Pos d) (3*r)).indicator 1
          ((flowAt Zf u t x).1 - (flowAt Zf u t y).1) *
          ENNReal.ofReal ((s x+s y)*((t-u)/r))) := by
  let X := (flowAt Zf u t x).1
  let Y := (flowAt Zf u t y).1
  by_cases hxy : X-Y ∈ closedBall (0:Pos d) (3*r)
  · rw [indicator_of_mem hxy,Pi.one_apply,one_mul]
    have hR : 0 ≤ r^(-alpha d e) := by positivity
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
    have hm (z : Phase d) (X Y : Pos d) :
        ‖midIntegrand k (1-(t-u)/h) (S z u) X Y (velJacAt Zf u t x v)‖ ≤
          B*s z * (A * r^(-(alpha d e + 1)) * (C*(t-u)*‖v‖)) := by
      have hv' := hv x v
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2),neg_sub] at hv'
      unfold midIntegrand
      rw [norm_mul, Real.norm_eq_abs (1-_)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (triangular_weight_bound hh hu)).trans ?_
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (hS z) ?_ (norm_nonneg _) (by have := hs z; positivity))
      exact ((fderiv ℝ k (X-Y)).le_opNorm _).trans (mul_le_mul (hk _) hv' (norm_nonneg _) (by positivity))
    refine (add_le_add (hm x X Y) (hm y Y X)).trans_eq ?_
    rw [show -(alpha d e + 1) = -alpha d e - 1 by ring,Real.rpow_sub hr,Real.rpow_one]
    ring
  · have hxy' : 2*r < ‖X-Y‖ := by
      rw [mem_closedBall_zero_iff,not_le] at hxy
      linarith
    have hyx' : 2*r < ‖Y-X‖ := by rw [norm_sub_rev]; exact hxy'
    simp only [remPos,midIntegrand,show (flowAt Zf u t x).1 = X from rfl,
      show (flowAt Zf u t y).1 = Y from rfl,hf _ hxy',hf _ hyx',zero_apply,
      inner_zero_right,mul_zero,sub_zero,enorm_zero,zero_le]

theorem pos_diag_point (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e : ℝ} (hα : 1+s ≤ alpha d e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h > 0,
      ∀ t ∈ Icc (0:ℝ) T,
      Measurable (fun z : Phase d × Phase d => posAccel K χ ψ r b h f a₀ Zf t z.1 z.2 z.2) ∧
      ∀ x y, ‖posAccel K χ ψ r b h f a₀ Zf t x y y‖ₑ ≤
        ENNReal.ofReal A * ENNReal.ofReal (r^(-alpha d e)) * ‖(kick K (f t) x y).2‖ₑ *
        ∫⁻ u in Icc (max (t-h) 0) t, (closedBall (0:Pos d) (3*r)).indicator 1
          ((flowAt Zf u t x).1 - (flowAt Zf u t y).1) *
          ENNReal.ofReal (((aAt a₀ Zf t x+b)⁻¹+(aAt a₀ Zf t y+b)⁻¹)*((t-u)/r)) := by
  obtain ⟨B,hB,hS⟩ := rem_midScore hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨C,hC,hV⟩ := rem_velJac hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨A,hA,hK⟩ := Kr_quant hd hs hK2 hKb hχ hα (by norm_num : (0:ℝ) < 1/2)
  refine ⟨A*B*C,by positivity,fun r hr' b hb h hh t ht => ⟨?_,?_⟩⟩
  · have hm := (rem_pos_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr'.1 hb.1 hh ht).comp
      (show Measurable (fun p : Phase d × Phase d => (p.1,p.2,p.2)) by fun_prop)
    exact hm
  intro x y
  unfold posAccel
  rw [intervalIntegral.integral_of_le (max_le (by linarith) ht.1)]
  have hfin : ENNReal.ofReal (A*B*C) * ENNReal.ofReal (r^(-alpha d e)) *
      ‖(kick K (f t) x y).2‖ₑ ≠ ⊤ := by finiteness
  rw [← lintegral_const_mul' _ _ hfin]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_set Ioc_subset_Icc_self).trans ?_)
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
  exact remPos_point (Zf := Zf) (e := e) (k := Kr K χ r)
    (S := midScore ψ b t f a₀ Zf) (s := fun x => (aAt a₀ Zf t x+b)⁻¹) hA hB hC hr'.1 hh hu
    (fun z => (hK r hr'.1 hr'.2 z).2.1) (fun z h => ((hK r hr'.1 hr'.2 z).2.2 (Or.inr h)).2)
    (fun x => inv_nonneg.mpr (add_nonneg (show 0 ≤ aAt a₀ Zf t x from (ha₀.2.1 _).1) hb.1.le))
    (hS b hb u hu' t ht) (hV u hu' t ht) x y _

#print axioms pos_diag_point
end KineticRiesz.Pro.MainC
