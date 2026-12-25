module
public import KRStatements07
public import KineticRiesz.Frozen.LaneF.PrMany
public import KineticRiesz.Frozen.LaneF.ThClass
public import KineticRiesz.Frozen.LaneF.LemPowers

section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Proposition 4.5 (pr:many, l.5028-5042), R-GEN default (grids of lem:powers as ∃-witnesses chosen
before `μ`, l.5025-5026), R-F8 (∃ procedure `Proc N R`), W-4 (every clause tying the output to
`R_n` verbatim). "Uniformly in these choices" is stated for every admissible selection
`N ↦ Rsel N`, which is equivalent for limits; the admissible set always contains `μ^{⊗n}`, so the
selection premise is satisfiable. "Deforming the orbits" is the source's eq:data/eq:noise notion
(l.3744-3752). The interval `[0,T]` is one of smooth existence (l.5022). -/
theorem pr_many (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (hq0 : 0 < q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ),
      PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      (∃ m, IsGridFamily q β η lam nG m side) ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, 0 < T →
        (∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ ∧
          ∃ F : ℝ → Phase d → ℝ,
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
            ∀ t ∈ Icc (0 : ℝ) T, pushDensity μ Φ t = densMeas (F t)) →
      ∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → Tendsto (fun n => b n / Real.log n) atTop (𝓝 0) →
      ∀ (ηs : ℕ → ℝ), (∀ n, 0 ≤ ηs n) → Tendsto ηs atTop (𝓝 0) →
      ∃ Proc : (N : ℕ) → Measure (Fin (nG N) → Phase d) → Config d N → ℝ,
        (∀ N (Rn : Measure (Fin (nG N) → Phase d)),
          IsProbabilityMeasure Rn → IsSymmetric Rn →
          InformationTheory.klDiv Rn (Measure.pi fun _ => densMeas μ) ≤ ENNReal.ofReal (b (nG N)) →
          (∀ h1 : 1 ≤ nG N, Rn.map (fun Z => Z ⟨0, h1⟩) ≤ ENNReal.ofReal (1 + ηs (nG N)) • densMeas μ) →
          Measurable (Proc N Rn) ∧ (∀ Z, 0 ≤ Proc N Rn Z) ∧
          IsProbabilityMeasure (configMeas (Proc N Rn)) ∧ IsSymmetric (configMeas (Proc N Rn)) ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Proc N Rn) ∧ HasCompactSupport (Proc N Rn)) ∧
        ∀ Rsel : (N : ℕ) → Measure (Fin (nG N) → Phase d),
          (∀ N, IsProbabilityMeasure (Rsel N) ∧ IsSymmetric (Rsel N) ∧
            InformationTheory.klDiv (Rsel N) (Measure.pi fun _ => densMeas μ)
              ≤ ENNReal.ofReal (b (nG N)) ∧
            ∀ h1 : 1 ≤ nG N,
              (Rsel N).map (fun Z => Z ⟨0, h1⟩) ≤ ENNReal.ofReal (1 + ηs (nG N)) • densMeas μ) →
          InitCond μ (fun N => configMeas (Proc N (Rsel N))) ∧
          EnergyCond s μ (fun N => configMeas (Proc N (Rsel N))) ∧
          (∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Proc N (Rsel N)))) ∧
            EqPaths (fun N => N) (fun _ => odeField s 1) T
              (fun N => configMeas (Proc N (Rsel N))) (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
          ∃ Ξ' : (N : ℕ) → Measure (DataSp d q (nG N) (side N)),
            (∀ N, Ξ' N univ ≤ 1 ∧ arrayLaw hq N (Ξ' N) ≤ configMeas (Proc N (Rsel N)) ∧
              ∀ᵐ ξ ∂(Ξ' N), NoiseOK θ ξ.2.1 ξ.2.2) ∧
            Tendsto (fun N => Ξ' N univ) atTop (𝓝 1) ∧
            Tendsto (fun N => etvDist ((Ξ' N univ)⁻¹ • (Ξ' N).map Prod.fst) (Rsel N))
              atTop (𝓝 0) :=
  by
    first | exact KineticRiesz.LaneF.pr_many | (apply KineticRiesz.LaneF.pr_many <;> assumption) | (simp only [PalomarKR07.riesz_iff] at *; apply KineticRiesz.LaneF.pr_many <;> assumption)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR07.riesz_iff]

end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Theorem 4.1 (th:class, l.3760-3779), R-GEN default (literal ∃-witness form, as R-H5): the
exponents and grids of lem:powers ("constructed in Section choice ... once and for all,
independently of f₀ and T", l.3740, l.3797-3798) are chosen before `μ` and `T`; for `q = 0`,
`n = N` (l.3743). δ depends on the fixed parameters, `μ` and `T` (l.3762). -/
theorem th_class (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ),
      (0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
        ∃ m, IsGridFamily q β η lam nG m side) ∧
      (q = 0 → ∀ N, nG N = N) ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ nG side Ξ →
              Tendsto (fun N => InformationTheory.klDiv ((Ξ N).map Prod.fst)
                  (Measure.pi fun _ : Fin (nG N) => densMeas μ) / ENNReal.ofReal (Real.log (nG N)))
                atTop (𝓝 0) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ →
              (∀ N, (Ξ N).map Prod.fst = Measure.pi fun _ : Fin (nG N) => densMeas μ) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) :=
  by
    first | exact KineticRiesz.LaneF.th_class | (apply KineticRiesz.LaneF.th_class <;> assumption) | (simp only [PalomarKR07.riesz_iff, PalomarKR07.tmax_eq] at *; apply KineticRiesz.LaneF.th_class <;> assumption)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Lemma 4.2 (lem:powers, l.3803-3824); one exponent choice for both parts. -/
theorem lem_powers (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq0 : 0 < q) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ β η lam A A' A'' R θ : ℝ,
      PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ (n m : ℕ → ℕ) (side : (N : ℕ) → Fin (n N) → Fin q → ℕ),
        IsGridFamily q β η lam n m side :=
  by
    first | exact KineticRiesz.LaneF.lem_powers | (apply KineticRiesz.LaneF.lem_powers <;> assumption) | (simp only [PalomarKR07.riesz_iff, PalomarKR07.tmax_eq] at *; apply KineticRiesz.LaneF.lem_powers <;> assumption)
end PalomarKR07.LaneF
end
end
