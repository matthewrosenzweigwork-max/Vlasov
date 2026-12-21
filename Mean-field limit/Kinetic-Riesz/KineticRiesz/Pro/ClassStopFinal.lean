module

public import KineticRiesz.Pro.ClassStopChoices
public import KineticRiesz.Pro.ClassUniform
public import KineticRiesz.Pro.ThMainZeroStop

/-! Survival bounds after choosing the two scale cutoffs. -/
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

theorem survival_bound (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨B₀,hB,hBa,hΔ⟩ := stop_scale d q s hp horb
  obtain ⟨χ,hχ,hχ0,hχ1⟩ := stop_cutoff
  exact survival_of_uniform_error hd hs0 hs hq0 hp horb hextra hP hG hb hT hTT hTst hζ χ
    hχ hχ0 hχ1 hB hBa (uniform_error hd hs0 hs hq0 hp horb hextra hP hG hb hT hTT hTst
      hζ χ hχ hχ0 hχ1 hB hΔ)

theorem survival_bound_singleton (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : q = 0) (hN : ∀ N, nG N = N)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q 0 0 β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨B₀,hB,hBa,hΔ⟩ := stop_scale d q s hp horb
  obtain ⟨χ,hχ,hχ0,hχ1⟩ := stop_cutoff
  exact survival_of_uniform_error_singleton hd hs0 hs hq0 hN hp horb hextra hP hG hb hT hTT hTst hζ χ
    hχ hχ0 hχ1 hB hBa (uniform_error_all (β := β) (η := η) (lam := lam) (R := R) (θ := θ)
      hd hs0 hs hp horb hextra (fun hpos => False.elim (hpos.ne' hq0)) (fun _ => hN)
      hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB hΔ)

#print axioms survival_bound
#print axioms survival_bound_singleton

end KineticRiesz.Pro.Class
