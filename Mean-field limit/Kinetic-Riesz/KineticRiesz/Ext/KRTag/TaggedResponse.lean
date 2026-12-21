module
public import KineticRiesz.Ext.KRTag.Identities
public import KineticRiesz.Ext.KRTag.ResponseMeas
public import KineticRiesz.Ext.KRTag.Coefficient

/-! The actual operator coefficient in the tagged identity. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem tagged_response (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {m : ℕ} (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0:ℝ) T) :
    ∃ (R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m) (C : ℝ), 0 ≤ C ∧
      Measurable (Function.uncurry fun z J => R z J) ∧
      ∀ z J, (∀ K, ‖R z J - R z K‖ ≤ C * ‖J-K‖) ∧
        (∀ t : Icc (0:ℝ) T, (R z J).1 t = ∫ u in (0:ℝ)..t, ((R z J).2.1 : ℝ → Pos d) u) ∧
        IntervalIntegrable (fun u => tagCoeff K f Zf z u ((R z J).1 (clampT T u))) volume 0 T ∧
        ∀ W, starDist tν (fun t => ∫ u in (0:ℝ)..t,
          tagCoeff K f Zf z u ((R z J).1 (clampT T u))) ((R z J).2 - W) ≤
          (m+1:ℝ≥0∞) * ‖W-J‖ₑ := by
  obtain ⟨hA,L,hL⟩ := tagCoeff_bounds hd hK2 hs hKb hr hw hf hT hsol hZ
  have hm (z : Phase d) : Measurable (tagCoeff K f Zf z) :=
    hA.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun z => response tν (hm z) (hL z),1 + max 1 (T:ℝ) * Real.exp (max 1 L * T),
    by positivity, ?_, fun z J => ⟨response_stability tν (hm z) (hL z) J,
      response_first tν (hm z) (hL z) J, response_integrable tν (hm z) (hL z) J,
      response_second tν (hm z) (hL z) htν J⟩⟩
  exact measurable_response (Ω := Phase d × VelSpace d T m)
    (A := fun p => tagCoeff K f Zf p.1) tν
    (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (fun p => hm p.1) (fun p => hL p.1) measurable_snd

#print axioms tagged_response
end KineticRiesz.Pro.Tagged
