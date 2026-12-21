module

public import KineticRiesz.Pro.GradMeanMaps

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Pro.GradPair

local instance : NormedAddCommGroup (Mat d) := inferInstance
local instance : NormedSpace ℝ (Mat d) := inferInstance
local instance : NormedAddCommGroup (MatDual d) := inferInstance
local instance : NormedSpace ℝ (MatDual d) := inferInstance


local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

theorem Bounds.mono {G : Type*} [NormedAddCommGroup G] {A B r ρ : ℝ} {F : Pos d → G}
    (h : Bounds A r ρ F) (hr : 0 < r) (hab : A ≤ B) :
    Bounds B r ρ F :=
  ⟨fun y => (h.1 y).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
   fun y y' => (h.2 y y').trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right hab (by positivity)) (norm_nonneg _))⟩


private theorem sm_prod {A B G : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace G] {v : Phase d → A} {P : Phase d → B}
    (F : A → B → G) (hc : Continuous fun p : A × B => F p.1 p.2)
    (hv : StronglyMeasurable v) (hp : StronglyMeasurable P) :
    StronglyMeasurable (fun z => F (v z) (P z)) :=
  hc.comp_stronglyMeasurable (hv.prodMk hp)

private theorem sm_leftD {v : Phase d → Pos d} {P : Phase d → Mat d}
    (hv : Continuous v) (hp : StronglyMeasurable P) :
    StronglyMeasurable (fun z => leftD (v z) (P z)) := by
  refine sm_prod leftD ?_ hv.stronglyMeasurable hp
  exact (argMap_cont.comp continuous_fst).clm_comp continuous_snd

private theorem paired_det {ω m : Phase d → ℝ} {S X : Phase d → Pos d} {k : Pos d → Mat d}
    {R W C r ρ : ℝ}
    (hρ : Continuous m) (hβg : Continuous fun z => m z • S z)
    (hWint : Integrable fun z => C * ω z)
    (hf : ∀ z, ‖m z‖ ≤ C * ω z) (hg : ∀ z, ‖m z • S z‖ ≤ C * ω z)
    (hCu : ∀ z, W * ω z ≤ C * ω z)
    (hdiff : ∀ z z', ‖z-z'‖ ≤ R →
      |m z - m z'| ≤ W * ω z * ‖z-z'‖ ∧
      ‖m z • S z - m z' • S z'‖ ≤ W * ω z * ‖z-z'‖)
    {P : Phase d → Mat d} (hP₁ : StronglyMeasurable P) (hP' : ∀ z, ‖P z‖ ≤ 1)
    {ξ : ℝ} (hξ₁ : ‖ξ‖ ≤ 1)
    (hl : Bounds C r ρ (fun y => ∫ z, leftMap (k (y - X z)) (m z)))
    (hr : Bounds C r ρ (fun y => ∫ z, rightMap (k (y - X z)) (m z • S z))) :
    TestData ω X k leftMap (fun z => leftD (ξ • m z • S z) (P z)) m R C r ρ ∧
    TestData ω X k rightMap (fun z => ξ • m z • P z) (fun z => m z • S z) R C r ρ := by
  constructor
  · refine ⟨left_norm, ?_, ?_, hρ, hWint.mono' hρ.aestronglyMeasurable
      (Filter.Eventually.of_forall hf), hf, ?_, hl⟩
    · have hv : Continuous (fun z => ξ • m z • S z) :=
        (show Continuous (fun _ : Phase d => ξ) from continuous_const).smul hβg
      exact sm_leftD hv hP₁
    · intro z
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (hP' _)).trans ((argMap_norm _).trans ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hξ₁).trans (hg _)
    · intro z z' hzz
      rw [Real.norm_eq_abs]
      exact (hdiff _ _ hzz).1.trans (mul_le_mul_of_nonneg_right (hCu _) (norm_nonneg _))
  · refine ⟨right_norm, ?_, ?_, hβg, hWint.mono' hβg.aestronglyMeasurable
      (Filter.Eventually.of_forall hg), hg, ?_, hr⟩
    · have hm : StronglyMeasurable (fun z => m z • P z) := hρ.stronglyMeasurable.smul hP₁
      exact (show StronglyMeasurable (fun _ : Phase d => ξ) from stronglyMeasurable_const).smul hm
    · intro z
      rw [norm_smul, norm_smul]
      exact (mul_le_of_le_one_left (by positivity) hξ₁).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hP' _)).trans (hf z))
    · intro z z' hzz
      exact (hdiff _ _ hzz).2.trans (mul_le_mul_of_nonneg_right (hCu _) (norm_nonneg _))

theorem deterministic {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {e : ℝ} (hαs : 1 + s ≤ alpha d e)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
    ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ orient : Bool,
    ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ P : ℝ → Phase d → Mat d,
    StronglyMeasurable (Function.uncurry P) → (∀ u z, ‖P u z‖ ≤ 1) →
      let X := fun c => (flowAt Zf u t c).1
      let k := oriented K χ r orient
      let S := score f Zf t ψ b a₀ u
      TestData (shearWeight w t) X k leftMap
        (fun z => leftD (ξ u • f t z • S z) (P u z)) (f t) R C r (rho d e) ∧
      TestData (shearWeight w t) X k rightMap
        (fun z => ξ u • f t z • P u z) (fun z => f t z • S z) R C r (rho d e) := by
  obtain ⟨W, hW, hwts⟩ := g8_tframe_weight_lip hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ R hR
  let : CompleteSpace (MatDual d →L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  obtain ⟨L, hL, hℓ⟩ := unshifted_uniform (G := MatDual d →L[ℝ] ℝ)
    hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ hχ hαs
  obtain ⟨J, hJ, hj⟩ := unshifted_uniform (G := Pos d →L[ℝ] ℝ)
    hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ hχ hαs
  set C := W + L + J
  have hWC : W ≤ C := by unfold C; linarith
  have hC : 0 ≤ C := hW.trans hWC
  refine ⟨C, hC, fun b hb u hu t ht r hr' o ξ hξ P hP hP' => ?_⟩
  intro X k S
  have hρ := (hsol.regular t ht).1.continuous
  have hω : ∀ z, 0 ≤ shearWeight w t z := fun _ => (hw.1 _).le
  have hCu : ∀ z, W * shearWeight w t z ≤ C * shearWeight w t z := fun z =>
    mul_le_mul_of_nonneg_right hWC (hω _)
  obtain ⟨hbound, hdiff⟩ := hwts b hb u hu t ht
  have hf : ∀ z, ‖f t z‖ ≤ C * shearWeight w t z := fun z => (hbound z).1.trans (hCu _)
  have hg : ∀ z, ‖f t z • S z‖ ≤ C * shearWeight w t z := fun z => (hbound z).2.trans (hCu _)
  have hSc : Continuous S := by
    obtain ⟨_, hS⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
    obtain ⟨_, hLip⟩ := (hS (min b 1) ⟨lt_min hb zero_lt_one, min_le_right _ _⟩ u hu).1
    have hsc : Continuous (regScore ψ b (aAt a₀ Zf u) (f u)) := by
      rw [score_min hψ ha₀ b u]
      exact hLip.continuous
    exact hsc.comp (flowAt_continuous hd hs hK2 hKb hr hw hsol hZ _ _)
  have hβg : Continuous (fun z => f t z • S z) := hρ.smul hSc
  have hWint := (integrable_shearWeight hw t).const_mul C
  have hP₁ : StronglyMeasurable (P u) :=
    hP.comp_measurable (measurable_const.prodMk measurable_id)
  have hξ₁ : ‖ξ u‖ ≤ 1 := hξ u
  refine paired_det hρ hβg hWint hf hg hCu hdiff hP₁ (hP' u) hξ₁ ?_ ?_
  · have hl := (hℓ b hb u hu t ht r hr' o).1 (leftMap (F := Mat d))
    refine hl.mono hr'.1 ?_
    exact (mul_le_of_le_one_right hL (left_norm (F := Mat d))).trans (by unfold C; linarith)
  · have hl := (hj b hb u hu t ht r hr' o).2 (rightMap (E := Pos d))
    refine hl.mono hr'.1 ?_
    exact (mul_le_of_le_one_right hJ (right_norm (E := Pos d))).trans (by unfold C; linarith)

#print axioms deterministic

end KineticRiesz.Pro.GradMean
