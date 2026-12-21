module

public import KineticRiesz.Pro.ClassDensC1
public import KineticRiesz.Pro.ClassDyadicContinuous

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.LemEstPicClass

theorem cutScore_continuous (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (ht : 0 ≤ Tst) (i : Fin n)
    (hg : Continuous (fun p : ℝ × Phase d => h (Ψ i (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) :
    Continuous (fun p : ℝ × Phase d × Pos d => cutScore f₀ h χ H Ψ i (clampT Tst p.1) p.2.1 p.2.2) := by
  let f := fun u => compDens f₀ Ψ i (clampT Tst u)
  let g := fun p : ℝ × Phase d × Pos d => h (Ψ i (clampT Tst p.1) 0 p.2.1)
  let L := H * Real.log n
  have hL := mul_nonneg hH (Real.log_natCast_nonneg n)
  have hf : Continuous (Function.uncurry f) := by
    have he := (show ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) expNegInvGlue from expNegInvGlue.contDiff).continuous
    simp only [f, bump_eq hb]
    exact continuous_const.mul (he.comp hg)
  obtain ⟨B,R,hreg⟩ := hΨ.regular
  have hfd := continuous_spatial_derivative hf (B := B) (R := R)
    (fun u => (hreg i _ (clampT_mem ht u)).1)
    (fun u z => (hreg i _ (clampT_mem ht u)).2.1 2 le_rfl z)
    (fun u => (hreg i _ (clampT_mem ht u)).2.2)
  let π := fun p : ℝ × Phase d × Pos d => (p.1,p.2.1)
  have hπ : Continuous π := by unfold π; fun_prop
  have hLg : Continuous (fun p => L * g p) := continuous_const.mul (hg.comp hπ)
  have hf' : Continuous (fun p : ℝ × Phase d × Pos d => f p.1 p.2.1) := hf.comp hπ
  have hd' : Continuous (fun p : ℝ × Phase d × Pos d => fderiv ℝ (f p.1) p.2.1 (0,p.2.2)) :=
    (hfd.comp hπ).clm_apply (continuous_const.prodMk continuous_snd.snd)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hpos : 0 < f p.1 p.2.1
  · have hm : ContinuousAt (fun u : ℝ × Phase d × Pos d =>
        χ (L * g u) * ((f u.1 u.2.1)⁻¹ * fderiv ℝ (f u.1) u.2.1 (0,u.2.2))) p :=
      (hχ.comp hLg).continuousAt.mul ((hf'.continuousAt.inv₀ hpos.ne').mul hd'.continuousAt)
    refine hm.congr ?_
    filter_upwards [hf'.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
    have hd := ((hreg i _ (clampT_mem ht y.1)).1.differentiable (by norm_num) y.2.1).hasFDerivAt
    have hv : HasFDerivAt (fun v => f y.1 (y.2.1.1,v))
        ((fderiv ℝ (f y.1) y.2.1).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2.1.2 :=
      hd.comp y.2.1.2 (g := f y.1) (f := fun v => (y.2.1.1,v)) (hasFDerivAt_prodMk_right y.2.1.1 y.2.1.2)
    have hlog := (Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y.2.1.2 hv
    simp only [Function.comp_def] at hlog
    change _ = χ (L * g y) * (if 0 < f y.1 y.2.1 then
      fderiv ℝ (fun v => Real.log (f y.1 (y.2.1.1,v))) y.2.1.2 y.2.2 else 0)
    rw [ite_eq_left hy, hlog.fderiv, smul_apply, smul_eq_mul]
    rfl
  · have hzero : g p ≤ 0 := by
      by_contra! hh
      apply hpos
      rw [show f p.1 p.2.1 = c₀ * Real.exp (-1 / g p) by
        unfold f g; rw [compDens, hb.2.2.1, ite_eq_left hh]]
      exact mul_pos (bump_c_pos hb) (Real.exp_pos _)
    have hcut : L * g p < 1/2 := (mul_nonpos_of_nonneg_of_nonpos hL hzero).trans_lt (by norm_num)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hLg.continuousAt.eventually (gt_mem_nhds hcut)] with y hy
    rw [cutScore, hχ0 _ hy.le, zero_mul]

end KineticRiesz.Pro.Class
