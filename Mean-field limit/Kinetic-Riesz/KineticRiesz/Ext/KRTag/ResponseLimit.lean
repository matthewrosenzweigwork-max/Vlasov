module
public import KineticRiesz.Ext.KRTag.TaggedResponse
public import KineticRiesz.Ext.KRTag.FiniteControl
public import KineticRiesz.Ext.KRTag.BddSquare
public import KineticRiesz.Ext.KRTag.ImpulseMeas

/-! Deterministic response with finite-particle comparison. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem tagged_response_finite (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {m : ℕ} (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0:ℝ) T)
    (k : ℕ) (hbdd : ∀ i : Fin k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, prodLaw f₀ (k+n) {Z | B ≤ ‖JN K K f T tν Z (Fin.castAdd n i)‖} ≤ ε) :
    ∃ (R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m) (C : ℝ), 0 ≤ C ∧
      Measurable (Function.uncurry fun z J => R z J) ∧
      (∀ z J, (∀ K, ‖R z J - R z K‖ ≤ C * ‖J-K‖) ∧
        (∀ t : Icc (0:ℝ) T, (R z J).1 t = ∫ u in (0:ℝ)..t, ((R z J).2.1 : ℝ → Pos d) u) ∧
        IntervalIntegrable (fun u => tagCoeff K f Zf z u ((R z J).1 (clampT T u))) volume 0 T ∧
        ∀ W, starDist tν (fun t => ∫ u in (0:ℝ)..t,
          tagCoeff K f Zf z u ((R z J).1 (clampT T u))) ((R z J).2 - W) ≤
          (m+1:ℝ≥0∞) * ‖W-J‖ₑ) ∧
      ∀ i : Fin k, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => prodLaw f₀ (k+n)
        {Z | ε ≤ ‖devN K (LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ)
            k tν n Z i - R (Z (Fin.castAdd n i)) (JN K K f T tν Z (Fin.castAdd n i))‖})
        atTop (𝓝 0) := by
  have hc := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  have hA := (tagCoeff_bounds hd hK2 hs hKb hr hw hf hT hsol hZ).1
  obtain ⟨L,hF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hL (z : Phase d) (t : ℝ) : ‖tagCoeff K f Zf z t‖ ≤ (L:ℝ) :=
    ((hF (clampT T t) (clampT T t).2).2.1 _).2
  have hm (z : Phase d) : Measurable (tagCoeff K f Zf z) :=
    hA.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun z => response tν (hm z) (hL z),1 + max 1 (T:ℝ) * Real.exp (max 1 (L:ℝ) * T),
    by positivity, ?_, fun z J => ⟨response_stability tν (hm z) (hL z) J,
      response_first tν (hm z) (hL z) J, response_integrable tν (hm z) (hL z) J,
      response_second tν (hm z) (hL z) htν J⟩, ?_⟩
  · exact measurable_response (Ω := Phase d × VelSpace d T m)
      (A := fun p => tagCoeff K f Zf p.1) tν
      (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fun p => hm p.1) (fun p => hL p.1) measurable_snd
  · intro i
    exact square_small (fun n => prodLaw f₀ (k+n)) k
      (fun n Z => ‖JN K K f T tν Z (Fin.castAdd n i)‖)
      (fun n Z => ‖devN K hc k tν n Z i -
        response tν (hm (Z (Fin.castAdd n i))) (hL (Z (Fin.castAdd n i)))
          (JN K K f T tν Z (Fin.castAdd n i))‖)
      (C := max 1 (T:ℝ) * T * L * Real.exp (max 1 (L:ℝ) * T) ^ 3)
      (by positivity) (fun _ _ => norm_nonneg _) (hbdd i)
      (fun n Z => finite_control hF hc hZ hK2.continuousOn
        (continuous_actual_force hd hK2 hs hKb hr hw hsol) hm hL tν n Z i)

#print axioms tagged_response_finite
end KineticRiesz.Pro.Tagged
