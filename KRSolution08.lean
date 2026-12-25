module
public import KRStatements08
public import KineticRiesz.Frozen.LaneF.ThMain
public import KineticRiesz.Frozen.LaneF.ExtraIffPoly
public import KineticRiesz.Frozen.LaneF.ExtraOfLtTwoDiv
public import KineticRiesz.Frozen.LaneF.ExtraFourIff
public import KineticRiesz.Frozen.LaneF.LemRestore

section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR08.riesz_iff]

end PalomarKR08
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Theorem 1.5 (th:main, l.387-409). One jointly chosen sequence `Q` carries every clause (R-F3).
For every `0 < T < T_max` the characteristic flow is the unique class solution on `[0,T]` (R-6b). -/
theorem th_main (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
      (∀ N, Measurable (Q N) ∧ (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
        IsSymmetric (configMeas (Q N))) ∧
      InitCond f₀ (fun N => configMeas (Q N)) ∧
      (VlasovEnergyFinite s f₀ → EnergyCond s f₀ (fun N => configMeas (Q N))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q N))) ∧
          EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N)) (densMeas f₀)
            (charPathOf hΦ.flow_continuous) ∧
          FixedLabelsLaw (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
          Tracking (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => Φ t) ∧
          (q = 0 → TVFixed (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => pushDensity f₀ Φ t))) ∧
      (∀ N, LowerSemicontinuous (Q N)) ∧
      (Continuous f₀ → ∀ N, Continuous (Q N)) ∧
      (LocallyLipschitz f₀ → ∀ N, LocallyLipschitz (Q N)) ∧
      (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ N, ContDiff ℝ k (Q N)) ∧
      (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ N, LocHolderCk k η (Q N)) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N)) ∧
      (HasCompactSupport f₀ → ∀ N, HasCompactSupport (Q N)) ∧
      (q = 0 →
        (∀ N, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∃ u w : Phase d → ℝ, IsProbDensity u ∧ IsProbDensity w ∧
          ∀ Z, Q N Z = a * ∏ i, u (Z i) + (1 - a) * ∏ i, w (Z i)) ∧
        Tendsto (fun N => InformationTheory.klDiv (configMeas (Q N)) (prodLaw f₀ N) / (N : ℝ≥0∞))
          atTop (𝓝 0)) :=
  by
    first | exact KineticRiesz.LaneF.th_main | (apply KineticRiesz.LaneF.th_main <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.th_main <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.377: "Equivalently, for p ≥ 4 the additional condition is eq:poly". -/
theorem extra_iff_poly (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ PolyCond (d - q) (orbitExcess d q s) :=
  by
    first | exact KineticRiesz.LaneF.extra_iff_poly | (apply KineticRiesz.LaneF.extra_iff_poly <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_iff_poly <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.381-382: "e < 2/(p+5) suffices for every p ≥ 4". -/
theorem extra_of_lt_two_div (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q)
    (he : orbitExcess d q s < 2 / (((d - q : ℕ) : ℝ) + 5)) :
    ExtraCond (d - q) (orbitExcess d q s) :=
  by
    first | exact KineticRiesz.LaneF.extra_of_lt_two_div | (apply KineticRiesz.LaneF.extra_of_lt_two_div <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_of_lt_two_div <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.383: "For p = 4 the exact additional condition is e < √5 - 2". -/
theorem extra_four_iff (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : d - q = 4) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ orbitExcess d q s < Real.sqrt 5 - 2 :=
  by
    first | exact KineticRiesz.LaneF.extra_four_iff | (apply KineticRiesz.LaneF.extra_four_iff <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_four_iff <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Lemma 4.4 (lem:restore, l.4944-4959). The entropy sandwich is stated in `ℝ≥0∞` without `toReal`
(R-1): `H(Q_k) ≤ (1-γ) H(P̄_k) + kγ log(1/γ)` and `(1-γ) H(P̄_k) ≤ H(Q_k) + h(γ)`, equivalent to the
source's two-sided real inequality under its proviso that `H(P̄_k|f^k)` is finite. -/
theorem lem_restore (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (f : Phase d → ℝ) (hf : IsProbDensity f)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ⊤ ∧ ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ)
    (hkin : kineticPart f < ⊤) :
    (∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
      IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
      P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f →
      (restoreQ h1 f P γ).map (fun Z => Z ⟨0, h1⟩) = densMeas f ∧
      ∀ k (hk1 : 1 ≤ k) (hk : k ≤ N),
        InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≠ ⊤ →
        InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k) ≤
            ENNReal.ofReal (1 - γ) *
              InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k)
            + ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
        ENNReal.ofReal (1 - γ) *
            InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≤
          InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k)
            + ENNReal.ofReal (Real.binEntropy γ)) ∧
    (VlasovEnergyFinite s f → ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) ∧
    (s = 0 → ∀ L : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergyTrunc L Z - vlasovEnergyTrunc L f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) :=
  by
    first | exact KineticRiesz.LaneF.lem_restore | (apply KineticRiesz.LaneF.lem_restore <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.lem_restore <;> assumption)
end PalomarKR08.LaneF
end
end
