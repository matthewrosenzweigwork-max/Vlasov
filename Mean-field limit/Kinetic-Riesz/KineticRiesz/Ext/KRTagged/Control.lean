module
public import KineticRiesz.Ext.SF14.Base
public import KineticRiesz.Impl.LaneC.LemPairAssembly

/-! Uniform velocity envelope for score-free pair occupation. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem exists_control (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (_hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Z) :
    ∃ (L : ℝ≥0) (Cw Me M1 Pd : ℝ), ∀ t, Control K f Z L Cw Me M1 Pd t := by
  obtain ⟨L,hL⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hL u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hL u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ L := fun u hu x =>
    ((hL u hu).2.1 x).1
  obtain ⟨Cenv, Me, hCenv, hMe, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨Cw,hW⟩ := hsol.weighted
  let Pd : ℝ := (L:ℝ) * T + L * (T:ℝ)
  have hPd : 0 ≤ Pd := by unfold Pd; positivity
  obtain ⟨m, hmM, hmI, hmB, hmInt, hmEnv⟩ := hEnv Pd hPd
  refine ⟨L,max Cw 0,Me,Cenv * (1 + Pd) ^ d,Pd,fun t =>
    ⟨hFL,?_,le_max_right _ _,hMe,by positivity,?_⟩⟩
  · intro u hu zz
    have hsub : Icc u (t:ℝ) ⊆ Icc (0:ℝ) T := Icc_subset_Icc hu.1 t.2.2
    have hvel (z : Phase d) : ‖(Z (clampT T u) t z).2 - z.2‖ ≤ (L:ℝ) * T := by
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun r => (Z (clampT T r) t z).2)
        (f' := fun r => vlasovForce K (f r) (Z (clampT T r) t z).1)
        (C := (L:ℝ)) (a := u) (b := (t:ℝ))
        (fun r hr' => by
          have hrT := hsub hr'
          have hdZ := (((hZ t z).2 ⟨r,hrT⟩).mono hsub).snd
          have hp : clampT T r = ⟨r,hrT⟩ := projIcc_of_mem _ hrT
          rw [hp]
          exact hdZ)
        (fun r hr' => hFB r (hsub (Ico_subset_Icc_self hr')) _) t ⟨hu.2,le_rfl⟩
      have hp : clampT T (t:ℝ) = t := projIcc_of_mem _ t.2
      simp only [hp,(hZ t z).1] at hmv
      rw [norm_sub_rev]
      exact hmv.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hu.1).trans t.2.2) L.2)
    simp only [P]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hvel zz.1) (hvel zz.2))
  · have hwc : Continuous w := hw.2.1.continuous
    have hwtm : Measurable (shearWeight w t) := by
      unfold shearWeight; exact (hwc.comp (by fun_prop)).measurable
    refine ⟨shearWeight w t,m,hwtm,(hsol.regular t t.2).1.continuous.measurable,
      hmM,hmI,hmB,hmInt,hmEnv t,fun z => ?_⟩
    exact ENNReal.ofReal_le_ofReal (((hW t t.2).1 z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le))

#print axioms exists_control
end KineticRiesz.Pro.SF
