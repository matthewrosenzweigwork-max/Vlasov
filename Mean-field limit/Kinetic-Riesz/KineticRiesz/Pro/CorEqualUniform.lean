module
public import KineticRiesz.Pro.CorEqualErrAssembly
public import KineticRiesz.Pro.CorEqualOmit
public import KineticRiesz.Pro.CorEqualSame
public import KineticRiesz.Pro.CorEqualDistinctFinal
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est
variable {d n q N : ℕ} {hq : 2*q ≤ d}
variable {T Tst s c₀ β A A' A'' : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem exact_uniform_error_all (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)

    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hAβ : A < β)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ} (hB : 0 < B₀)
    (hΔ : 1 < B₀ * (((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s))) :
    OrdinaryUniformError s hq f₀ h ζ β T Tst A A' A'' B₀ χ := by
  have hTm := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  refine exact_uniform_of_estimates hd hs0 hs hp horb hq0 hβ hrate hb hT hTT hTst hζ χ hχ hχ0 hχ1 ?_ ?_ ?_
  · exact exact_omission_all hd hs0 hs hp horb hq0 hβ hrate hAβ hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB hΔ
  · exact exact_same_label d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T hTm hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  · exact exact_distinct_label d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T hT hTm Tst hTT hTst ζ hζ χ hχ hχ0 hχ1


end KineticRiesz.Pro.EqualGrid
