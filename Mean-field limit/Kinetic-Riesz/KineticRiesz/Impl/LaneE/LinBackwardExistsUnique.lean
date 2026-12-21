module

public import KineticRiesz.LaneE.LinBackwardExists

/-!
# Provider for `KineticRiesz.linBackward_existsUnique` (Lane E)

Exports `KineticRiesz.Impl.LaneE.linBackward_existsUnique`. Imported only by the frozen anchor.
Existence is `KineticRiesz.LaneE.linBackward_exists` (Neumann series). Uniqueness is
`KineticRiesz.LaneE.linBackward_unique` (Grönwall in sup norm via linBackward_B0).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE

open KineticRiesz.Fluct

theorem linBackward_existsUnique {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    ∃! G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G := by
  obtain ⟨G, hG⟩ := KineticRiesz.LaneE.linBackward_exists hd hK2 hs hKb hr hw hf hT hsol hZ t g
    hg hgc
  exact ⟨G, hG, fun G' hG' =>
    KineticRiesz.LaneE.linBackward_unique hd hK2 hs hKb hr hw hf hT hsol hZ t g hG' hG⟩

end KineticRiesz.Impl.LaneE
