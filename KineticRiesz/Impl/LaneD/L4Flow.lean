module

public import KineticRiesz.Impl.LaneD.TwoTime

/-!
# lem:local, node L4 step 3a: backward characteristics at a terminal time (lane D)

Source: proof of lem:local, l.9640-9672. For the flow `Y` of a field `H`, with inverse `Yi`, and a terminal time `t`, the
backward characteristics are `Z u = Y u ∘ Yi t`, and the propagator is `P z u r = D(Y u ∘ Yi r)(Y r (Yi t z))`.
`l4_flow` gives the hypotheses of VarTop/L4Rep in exactly their form: `JC Z`, the variational identity with terminal time
`t`, and continuity of `P z` with the propagator identity.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function

namespace KineticRiesz.Impl.LaneD.L4Flow

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.TwoTime

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem l4_flow {H Y Yi : ℝ → B → B} (hH : JC H) (hY : JC Y)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hDY : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) (t : ℝ) :
    JC (fun u => Y u ∘ Yi t) ∧
    (∀ u z, fderiv ℝ (Y u ∘ Yi t) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) ((Y r ∘ Yi t) z)).comp (fderiv ℝ (Y r ∘ Yi t) z)) ∧
    ∀ z, Continuous (uncurry fun u r => fderiv ℝ (Y u ∘ Yi r) (Y r (Yi t z))) ∧
      ∀ u r, fderiv ℝ (Y u ∘ Yi r) (Y r (Yi t z)) =
        1 - ∫ s in u..r, (fderiv ℝ (H s) ((Y s ∘ Yi t) z)).comp
          (fderiv ℝ (Y s ∘ Yi r) (Y r (Yi t z))) :=
  ⟨JC.comp hY (JC.const (X := ℝ) (hYs t).2),
    fun u z => fderiv_twoTime hH hY hinv hYs hDY u t z,
    fun z => ⟨continuous_propagator hY hinv hYs (Yi t z), propagator_eq hH hY hinv hYs hDY t z⟩⟩

end KineticRiesz.Impl.LaneD.L4Flow
