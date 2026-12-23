module

public import KineticRiesz.Pro.ClassSurvivalBudget
public import KineticRiesz.Pro.ClassSurvivalRow

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass

variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

def comparisonRegion (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (spec exc : Finset (Fin n))
    (H A A' A'' t : ℝ) : Set (Config d n) :=
  {x | (∀ i, 1/(H*Real.log n) < h (Ψ i t 0 (x i))) ∧
       (∀ i, 0 < compDens f₀ Ψ i t (x i)) ∧
       (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) ∧
       (∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
          (n:ℝ)^(-A') < gridDist q hq (x i).1 (x j).1) ∧
       (∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
          (n:ℝ)^(-A'') < gridDist q hq (x i).1 (x j).1)}

def AccGap (s : ℝ) (hq : 2*q ≤ d) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (exc : Finset (Fin n)) (T A Dpow : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Config d n,
      (∀ i, 0 < compDens f₀ Ψ i t (x i)) →
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) →
      ∀ i, ‖accR s hq N side exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (x i).1‖ ≤ (n:ℝ)^Dpow

def SurvivalDerivative (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (ζ : Pos d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (spec exc : Finset (Fin n)) (T H A A' A'' Dpow B : ℝ) (Q W : ℝ → Config d n → ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) T, ∀ X : ℝ → Config d n,
    X t ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t →
    (∀ i, HasDerivWithinAt (fun u => X u i)
         ((X t i).2,accR s hq N side exc (fun j => (X t j).1) i) (Icc (0:ℝ) T) t) →
      (∀ i, ‖accR s hq N side exc (fun j => (X t j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (X t i).1‖ ≤ (n:ℝ)^Dpow) →
      (∃ v, HasDerivAt (fun u => Q u (X u)) v t ∧ |v| ≤ (n:ℝ)^(B-2)) ∧
      ∃ v, HasDerivAt (fun u => Real.log (repDensity f₀ Ψ u (X u)) + Q u (X u)) v t ∧
        |v| ≤ W t (X t)

theorem survival_row_law (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (Q W : ℝ → Config d n → ℝ)
    {T c C ξ l γ : ℝ} (hn : 1 < (n : ℝ)) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hc : 0 < c) (hC : 0 ≤ C) (hg : 0 ≤ γ) (hgξ : 3*l + γ ≤ ξ)
    (hr : ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n)
    {R M H B K Cp : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B) (hH : 0 < H) (hHn : H ≤ n)
    (hlg : 1 ≤ l*Real.log n/2) (hHr : 1 + 3*l + B + γ ≤ H/2) (hKr : 3*l + B + γ ≤ K*l/2)
    (hV : c₀ * (volume (Metric.closedBall (0 : Phase d) R)).toReal ≤ C)
    (hL : 0 < R) (hM : 0 ≤ M) (hCp : 0 ≤ Cp)
    {η lam A A' A'' Csp δ : ℝ} {Kx : Set (Pos d)} {m : ℕ}
    (spec exc : Finset (Fin n)) (hse : spec ⊆ exc)
    (hcube : ∀ i, i ∉ exc → ∀ j, side i j = m)
    (hsp : ∀ i ∈ spec, ∀ j, |(side i j : ℝ) - m| ≤ Csp * Real.sqrt m)
    (hex : ∀ i ∈ exc \ spec, ∀ j, |(side i j : ℝ) - m| ≤ Csp * (n : ℝ) ^ lam)
    (ha : ∀ j, 0 ≤ famA A A' A'' j)
    (hrad1 : ∀ j, 2*(n : ℝ) ^ (-famA A A' A'' j) ≤ 1)
    (hcard : ∀ j, ((famPairs spec exc j).card : ℝ) ≤ Cp * (n : ℝ)^(famU η j))
    (hγ : ∀ j, 3*l + famU η j - famA A A' A'' j * (((d-q : ℕ) : ℝ)-1) ≤ -γ)
    (hδ : 0 < δ)
    (hdata : SurvivalData hq f₀ h Ψ T Tst Kx δ R M)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ univ))
    {Dpow : ℝ} (hDpow : Dpow + 1 ≤ B - 2)
    (hdiff : AccGap s hq f₀ ζ N side Ψ exc T A Dpow)
    (hder : SurvivalDerivative s hq f₀ h ζ N side Ψ spec exc T H A A' A'' Dpow B Q W)
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T, ComparisonLaw (repLaw f₀ Ψ t)
      (comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t) (W t) (Q t)
      (l*Real.log n) K c C ((n:ℝ)^(-ξ))) :
    ∃ (Y : ℝ → Config d n → Config d n) (S : Set (Config d n))
        (acc : ℝ → Config d n → Fin n → Pos d),
    survivors s hq lam A A' A'' Kx δ T Csp N m side Y S acc ∧ MeasurableSet S ∧
    Measurable (fun p : Config d n × ℝ => Y p.2 p.1) ∧
    prodLaw f₀ n Sᶜ ≤ ENNReal.ofReal
      ((T * (C+C+C+c*C) + (T+2)*(2*C) +
        (Fintype.card (Fin 3) : ℝ) * (Cp * sbConst d q M R R * (1 + (T*(2*R) + 1) * 2 ^ (d-q)))) *
        (n : ℝ) ^ (-γ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      ((prodLaw f₀ n).restrict S).map (Y t) ≤
        (n : ℝ≥0∞) ^ (3*l) • Measure.pi (fun i => densMeas (compDens f₀ Ψ i t)) := by

  have hpe := fun t ht => (hlaw t ht).2.2.2
  choose! P E hPE using hpe
  refine survival_row hd hs hsd hζ hb hΨ Q P E hn hT hTT hc hC hg hgξ hr
    hdata.prob hQ (fun t ht => (hPE t ht).1) (fun t ht => (hPE t ht).2.1)
    (fun t ht => (hlaw t ht).2.1)
    (fun t ht => (hPE t ht).2.2.2.2.1)
    (fun t ht => (hPE t ht).2.2.2.2.2)
    hl hB hH hHn hlg hHr hKr hV hdata.norm_le
    (fun t ht => (hlaw t ht).2.2.1) hL hM hL.le hCp hdata.density hdata.radius
    spec exc hse hcube hsp hex ha hrad1 hcard hγ hδ hdata.support hdata.deriv
    hDpow hdiff (fun t ht => (hPE t ht).2.2.1) ?_
  intro t ht X hh hpos hA hA' hA'' _ hode hgap
  have hx : X t ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t := ⟨hh,hpos,hA,hA',hA''⟩
  obtain ⟨hv,v,hv',hv''⟩ := hder t ht X hx hode hgap
  exact ⟨hv,v,hv',hv''.trans ((hPE t (Ioo_subset_Icc_self ht)).2.2.2.1 _ hx)⟩

end KineticRiesz.Pro.Class
