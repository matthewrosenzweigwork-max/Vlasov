module
public import KineticRiesz.Ext.KRTight.Holder
public import KineticRiesz.Ext.KRTight.Fixed

/-! Path-space tightness once the Hölder seminorm estimate is known. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

local instance : MeasurableSpace (Hq d q) := borel _
local instance : BorelSpace (Hq d q) := ⟨rfl⟩


theorem zeta_path_tight (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hq : (d:ℝ) < q) {γ : ℝ} (hγ : 0 < γ)
    (hmod : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ N in atTop,
      Q N {Z | ¬ ∀ t s, dist (zeta hq hf hsol N Z t) (zeta hq hf hsol N Z s) ^ 2 ≤
        M * |(t:ℝ) - s| ^ γ} ≤ ε) :
    IsTightMeasureSet (range fun N => (Q N).map (zeta hq hf hsol N)) := by
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,T.2⟩⟩
  refine path_tight_of_holder (zeta_measurable hq hf hsol hK2 hKb hs)
    (zeta_fixed_tight hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hq) hγ ?_
  simpa only [Subtype.dist_eq,Real.dist_eq] using hmod

#print axioms zeta_path_tight
end KineticRiesz.Pro.Fluct
