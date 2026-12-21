module

public import KineticRiesz.Pro.ClassErrAssembly
public import KineticRiesz.Pro.ClassOmit
public import KineticRiesz.Pro.ClassSame
public import KineticRiesz.Pro.ClassDistinctFinal

/-! Uniform estimates on the full material derivative remainder in eq:expand. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClass
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

/-- Simultaneously for the grid and singleton branches. -/
theorem uniform_error_all (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      IsGridFamily q β η lam nG m sd)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ} (hB : 0 < B₀)
    (hΔ : 1 < B₀ * (((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s))) :
    UniformComparisonError s hq f₀ h ζ nG m sd T Tst A A' A'' B₀ χ := by
  have hTm := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  have hg : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m sd :=
    fun hq0 => ⟨(hgrid hq0).1, m, (hgrid hq0).2⟩
  refine uniform_of_estimates hd hs0 hs hp horb hextra hg hgrid0 hb hT hTT hTst hζ χ hχ hχ0 hχ1 ?_ ?_ ?_
  · exact omission_all hd hs0 hs hp horb hextra hgrid hgrid0 hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB hΔ
  · exact same_label d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd hg hgrid0
      f₀ c₀ h hb T hTm Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  · exact distinct_label d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd hg hgrid0
      f₀ c₀ h hb T hT hTm Tst hTT hTst ζ hζ χ hχ hχ0 hχ1

theorem uniform_error (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ} (hB : 0 < B₀)
    (hΔ : 1 < B₀ * (((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s))) :
    UniformComparisonError s hq f₀ h ζ nG m sd T Tst A A' A'' B₀ χ :=
  uniform_error_all (β := β) (η := η) (lam := lam) (R := R) (θ := θ) hd hs0 hs hp horb hextra
    (fun _ => ⟨hP,hG⟩) (fun he => absurd he hq0.ne') hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB hΔ

#print axioms uniform_error_all
#print axioms uniform_error

end KineticRiesz.Pro.Class
