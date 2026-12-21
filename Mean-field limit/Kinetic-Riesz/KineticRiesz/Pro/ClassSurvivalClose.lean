module

public import KineticRiesz.Pro.ClassSurvivalDerivative
public import KineticRiesz.Impl.LaneF.ExistsDyadicPartition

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

variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

def UniformComparisonError (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ)
    (ζ : Pos d → ℝ) (nG m : ℕ → ℕ) (sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (T Tst A A' A'' B₀ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
  ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
  ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
  ∀ r₀ : ℝ, 0 < r₀ →
  ∃ D L ε : ℝ, 0 < D ∧ 0 < ε ∧
  ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
  ∀ spec exc : Finset (Fin (nG N)), spec ⊆ exc →
  (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
  ∃ S : Finset ℕ, (∀ k ∈ S, (nG N:ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      ComparisonError (fun i => densMeas (compDens f₀ Ψ i t))
        (comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t)
        (residualMagnitude s hq f₀ h χ H φ N (sd N) Ψ bst ζ exc S t)
        S (repAvgV s hq f₀ h χ H φ N (sd N) Ψ bst t) D L ε ξ

theorem ComparisonError.relax
    {E : Type*} [MeasurableSpace E] {μ : Fin n → Measure E}
    {G : Set (Fin n → E)} {X : (Fin n → E) → ℝ}
    {S : Finset ℕ} {U : ℕ → Fin n → Fin n → E → E → ℝ} {D L ε ξ ξ' : ℝ}
    (h : ComparisonError μ G X S U D L ε ξ) (hξ : ξ' ≤ ξ) (hD : 0 ≤ D)
    (hn : 1 ≤ (n:ℝ)) : ComparisonError μ G X S U D L ε ξ' := by
  obtain ⟨W,F,hW,hF,hF0,hF1,hX⟩ := h
  exact ⟨W,F,hW,hF,hF0,hF1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hξ)) hD)),hX⟩

/-- Reduce the positive-grid survival assertion to one quantitative estimate
on the actual TC-4–7 remainder. The dyad scaling and stopping parameters
are chosen before using comparison-error constants. -/
theorem survival_of_uniform_error (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ}
    (hB₀ : 0 < B₀) (hB₀a : B₀*(((d-q:ℕ):ℝ)/2 + orbitExcess d q s - 1/2) < 1)
    (herr : UniformComparisonError s hq f₀ h ζ nG m sd T Tst A A' A'' B₀ χ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨ξ₀,H₁,b₁,hξ₀,hb₁,h₁⟩ := herr
  obtain ⟨H₂,b₂,hb₂,h₂⟩ := tc8 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun _ => ⟨hP,m,hG⟩) (fun he => absurd he hq0.ne') f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H₃,b₃,hb₃,h₃⟩ := surv_deriv_eventually hd hs0 hs hq0 hp horb hextra hP hG
    hb hT hTT hTst hζ χ hχ hχ0 hχ1 B₀
  let a := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  let ξ := min ξ₀ ((1/(2*a))*((1/4 - orbitExcess d q s)/2))
  let B := correctionExp a s A B₀
  have ha : 0 < a := by
    have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
    unfold a orbitExcess
    linarith [le_max_right (s+1-((d:ℝ)+q)/2) (0:ℝ)]
  have hA : 0 < A := by
    obtain ⟨_,_,_,_,_,h₄,h₅,h₆,_⟩ := hP
    exact (h₆.trans_le h₅).trans h₄
  have hB : 0 ≤ B := by unfold B correctionExp; positivity
  have hpow : A*(s+1)+1+1 ≤ B-2 := by
    unfold B correctionExp
    linarith [mul_pos hB₀ (show 0 < a+1 by positivity)]
  have hξ : 0 < ξ := lt_min hξ₀
    (mul_pos (by positivity) (half_pos (sub_pos.mpr horb)))
  let bst := min b₁ (min b₂ b₃)
  have hbst : 0 < bst := by unfold bst; positivity
  obtain ⟨φ,φfar,hφ⟩ := exists_dyadicPartition bst hbst

  refine survival_of_estimate hd hs0 hs hq0 hp horb hextra hP hG hb hT hTT hTst hζ
    (H₀ := max H₁ (max H₂ H₃)) hB hpow hξ ?_
  intro H hH' hH K hK
  obtain ⟨hH₁,hH'⟩ := max_le_iff.mp hH'
  obtain ⟨hH₂,hH₃⟩ := max_le_iff.mp hH'
  have hb₂' : bst ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃' : bst ≤ b₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀,hr₀,h₈⟩ := h₂ H hH₂ bst hbst hb₂' φ φfar hφ B₀ K hB₀ hB₀a hK
  obtain ⟨D,L,ε,hD,hε,herr⟩ := h₁ H hH₁ hH bst hbst (min_le_left _ _) φ φfar hφ r₀ hr₀
  obtain ⟨c,C,hc,hC,hev⟩ := h₈ D L ε ξ hD hε (min_le_right _ _)
  have hdv := h₃ H hH₃ bst hbst hb₃' φ φfar hφ
  have hn := KineticRiesz.Impl.LaneA.ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  refine ⟨c,C,hc,hC,fun l => ?_⟩
  filter_upwards [hev,hdv,herr,hn.eventually (eventually_ge_atTop 1)] with N h8 hder herr' hn'
  refine ⟨h8.1,?_⟩
  intro Ψ hΨ spec exc hse hcub hlg hlg'
  obtain ⟨S,hS,he⟩ := herr' Ψ hΨ spec exc hse hcub
  obtain ⟨hQ,hQ'⟩ := hder Ψ hΨ spec exc S (fun k hk => (hS k hk).1)
  refine ⟨_,_,hQ,hQ',?_⟩
  intro t ht
  exact h8.2 Ψ hΨ t ht S hS _ _ ((he t ht).relax (min_le_left _ _) hD.le hn') _ hlg hlg'

#print axioms survival_of_uniform_error

end KineticRiesz.Pro.Class
