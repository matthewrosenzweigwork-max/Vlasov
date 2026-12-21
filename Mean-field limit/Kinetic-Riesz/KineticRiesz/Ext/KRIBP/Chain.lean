module
public import KineticRiesz.Ext.KRIBP.Along
public import KineticRiesz.Ext.KRIBP.Track
public import KineticRiesz.LaneE.BC1
public import KineticRiesz.Ext.KRIBP.Perturbed

/-! F5 single-trajectory chain rule. Compensate the source along the trajectory,
then compare its point at a nearby time with a characteristic pulled back to
the fixed time. The ordinary spatial derivative at the fixed time suffices. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem backward_chain {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (t : Icc (0:ℝ) T) (g : Phase d → ℝ) (G : Icc (0:ℝ) t → Phase d → ℝ)
    (hG : BackwardSolves K T (fun a => f a) Zf t g G)
    (hSm : Measurable (Function.uncurry fun (b : ℝ) (z : Phase d) =>
      linSource K (f (clampT T b)) (G (clampSub t b)) z))
    (x : ℝ → Phase d) (E : ℝ → Pos d) (hE : ContinuousOn E (Icc (0:ℝ) t))
    (hx : ∀ a ∈ Icc (0:ℝ) t, HasDerivWithinAt x
      ((x a).2, vlasovForce K (f a) (x a).1 + E a) (Icc (0:ℝ) t) a) :
    IntervalIntegrable (fun a => fderiv ℝ (G (clampSub t a)) (x a) (0,E a) -
      linSource K (f a) (G (clampSub t a)) (x a)) volume 0 t ∧
    g (x t) - G ⟨0,le_rfl,t.2.1⟩ (x 0) =
      ∫ a in (0:ℝ)..t, fderiv ℝ (G (clampSub t a)) (x a) (0,E a) -
        linSource K (f a) (G (clampSub t a)) (x a) := by
  let I := Icc (0:ℝ) (t:ℝ)
  let Y (r b : ℝ) := Zf (clampT T r) (clampT T b) (x b)
  let S (r : ℝ) := linSource K (f (clampT T r)) (G (clampSub t r))
  let B (a : ℝ) := fderiv ℝ (G (clampSub t a)) (x a) (0,E a)
  let U (a : ℝ) := G (clampSub t a) (x a)
  let e (a : ℝ) : Phase d := (0,E a)
  have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,t.2.1⟩
  have hI : I ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right t.2.2
  have hxt : ContinuousOn x I := fun a ha => (hx a ha).continuousWithinAt
  have hz := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  have hdiag (a : ℝ) (_ : a ∈ I) : Y a a = x a := (hZ _ _).1
  obtain ⟨L,_,hL,_⟩ := LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by linarith only [LaneA.one_add_lt_of_eqRange hr]) hw hsol
  have hv : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith (max 1 L) (phaseFieldAt K f a) :=
    fun a ha => LaneA.phaseField_lipschitz (F := fun u => vlasovForce K (f u)) (t := a) (hL a ha)
  obtain ⟨hY,hdY⟩ := perturbed_flow hZ hv hz t x E hE hx
  obtain ⟨C,hC⟩ := hG.2.1
  obtain ⟨D,hD⟩ := LaneE.linBackward_BC1 hd hK2 hs hKb hr hw hf hT hsol
  have hS (r : ℝ) : ContDiff ℝ 1 (S r) ∧ ∀ z, |S r z| ≤ D*C ∧ ‖fderiv ℝ (S r) z‖ ≤ D*C :=
    hD (clampT T r) (clampT T r).2 (G (clampSub t r)) (hG.1 (clampSub t r)) C (hC (clampSub t r))
  have H := duhamel_track t.2.1 (fun a => G (clampSub t a)) S g x e Y hxt
    (continuousOn_const.prodMk hE) hY hdiag hdY hSm
    (fun a => (hG.1 (clampSub t a)).differentiable one_ne_zero)
    (fun a z => (hC (clampSub t a) z).2) hS
    (fun b a ha => backward_along hZ hv hG b (x b) a ha)
  change IntervalIntegrable (fun a => B a - S a (x a)) volume 0 t ∧
    g (x t) - U 0 = ∫ a in (0:ℝ)..t, B a - S a (x a) at H
  obtain ⟨hi',heq⟩ := H
  have heq0 : U 0 = G ⟨0,le_rfl,t.2.1⟩ (x 0) := by
    unfold U
    rw [show clampSub t 0 = ⟨0,le_rfl,t.2.1⟩ from projIcc_of_mem _ h₀]
  have he : EqOn (fun a => B a - S a (x a))
      (fun a => B a - linSource K (f a) (G (clampSub t a)) (x a)) [[(0:ℝ),(t:ℝ)]] := by
    rw [uIcc_of_le t.2.1]
    intro a ha
    have hp : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 (hI ha))
    simp only [S,hp]
  rw [heq0] at heq
  refine ⟨?_, heq.trans (intervalIntegral.integral_congr he)⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1] at hi' ⊢
  rw [uIcc_of_le t.2.1] at he
  exact (integrableOn_congr_fun he measurableSet_Icc).mp hi'

#check backward_chain
#print axioms backward_chain
end KineticRiesz.Pro.Fluct
