module
public import KineticRiesz.Ext.KRTight.Velocity
public import KineticRiesz.Ext.KRTight.PlaneMoment
public import KineticRiesz.Ext.KRField.Plane
public import KineticRiesz.Impl.LaneE.CriterionPathErr

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}


theorem transport_second (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      MemLp (fun y => planeDeriv ξ y (y.2, vlasovForce K (f t) y.1)) 2 (densMeas (f t)) ∧
      eLpNorm (fun y => planeDeriv ξ y (y.2, vlasovForce K (f t) y.1)) 2 (densMeas (f t)) ≤
        B * ENNReal.ofReal (1 + ‖ξ‖^2) := by
  obtain ⟨A,hA,ha⟩ := velocity_second hw hsol
  obtain ⟨C,hC⟩ := force_bounds hd hs hK2 hKb hr hw T.2 hsol
  obtain ⟨L,hL,hD⟩ := planeDeriv_norm_le d
  let R := A ^ ((↑(2:ℕ) : ℝ)⁻¹)
  have hR : R ≠ ⊤ := by unfold R; finiteness
  let B := ENNReal.ofReal L * (R + ‖(C : ℝ)‖ₑ)
  have hB : B ≠ ⊤ := by unfold B; finiteness
  refine ⟨B,hB,?_⟩
  intro t ht ξ
  let μ := densMeas (f t)
  have hμ : IsProbabilityMeasure μ :=
    KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol ht
  let v := fun y : Phase d => ‖y.2‖
  let u := fun _ : Phase d => (C:ℝ)
  have hv : eLpNorm v 2 μ ≤ R := by
    have h := ha t ht
    have hv' : (eLpNorm v 2 μ)^2 ≤ A := by
      rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm μ v continuous_snd.norm.aestronglyMeasurable]
      simpa only [v,enorm_norm] using h
    rw [← ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) (eLpNorm v 2 μ)]
    exact ENNReal.rpow_le_rpow hv' (by positivity)
  have hu : eLpNorm u 2 μ = ‖(C:ℝ)‖ₑ := by
    rw [show u = (fun _ : Phase d => (C:ℝ)) from rfl,
      eLpNorm_const _ (by norm_num) (NeZero.ne _),measure_univ,ENNReal.one_rpow,mul_one]
  let g := fun y : Phase d => planeDeriv ξ y (y.2,vlasovForce K (f t) y.1)
  have hc : Continuous g := by
    have hfc := (hC t ht).2.continuous
    unfold g planeDeriv plane
    fun_prop
  have hgb (y : Phase d) : ‖g y‖ ≤ ((L * (1 + ‖ξ‖^2)) • (v + u)) y := by
    refine ((planeDeriv ξ y).le_opNorm _).trans ?_
    refine mul_le_mul (hD _ _) ?_ (norm_nonneg _) (by positivity)
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right C.2) (((hC t ht).1 _).trans
      (le_add_of_nonneg_left (norm_nonneg y.2)))
  have he : eLpNorm g 2 μ ≤ B * ENNReal.ofReal (1 + ‖ξ‖^2) := by
    refine (eLpNorm_mono_real hc.aestronglyMeasurable hgb).trans ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
      ENNReal.ofReal_mul hL.le]
    refine (mul_le_mul_right ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add hv hu.le)) _).trans_eq ?_
    unfold B
    ac_rfl
  exact ⟨he.trans_lt (ENNReal.mul_lt_top hB.lt_top ENNReal.ofReal_lt_top),he⟩

#print axioms transport_second
end KineticRiesz.Pro.Fluct
