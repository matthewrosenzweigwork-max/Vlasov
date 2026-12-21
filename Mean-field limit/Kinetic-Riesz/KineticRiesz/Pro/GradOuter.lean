module
public import KineticRiesz.Pro.GradOuterAverage
public import KineticRiesz.Pro.GradPairTime
public import KineticRiesz.Pro.GradMeanCutoff

/-! # Second-range conditional means, exterior integral
This reduction keeps the constants before all varying scales. The
deterministic bound for a single pair controls the whole conditional
expectation on the exceptional set. Source lines 2637–2736 and G8 handoff §2.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}
open KineticRiesz.Pro.GradPair KineticRiesz.Pro.GradMean

theorem qasm_mean_le_of_fixed (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hfix : QFixed s K χ ψ f a₀ Zf) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1/2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ CA : ℝ, 0 < CA ∧ ∃ C Cq : ℝ, 0 ≤ C ∧ 0 ≤ Cq ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep I₂ : Finset (Fin N), ∀ p q : Fin N × Fin N,
      p.1 ≠ p.2 → p.1 ∈ keep → p.2 ∈ keep → Disjoint (pairSet p) (pairSet q) →
      Disjoint I₂ (pairSet p) → Disjoint I₂ (pairSet q) →
    ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ h : ℝ, 0 < h →
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
      (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,
    ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t → t-u₀ ≤ h →
      (∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
        (fun Y => qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (keep \ pairSet q)
          ξ P Achoice scoreAt orient I₂ Y p.1 p.2) Z ^ 2 ∂densAtN f t N) ≤
      (C * ((N : ℝ) - 1)⁻¹ * h^2 * r^(rho d e - 1) * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e)) *
        ((N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e)) + r * H^e)) ^ 2 +
      (h / ((N : ℝ) - 1) * (h * (Cq * b⁻¹ * (r^(-(1 + s + 1)) *
        afieldBndU CA K₀ δ H M (alpha d e) N)))) ^ 2 *
        (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal := by
  obtain ⟨τ₀,hτ₀,hfixed⟩ := hfix
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨CA,hCA,hA⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  obtain ⟨Cs,hCs,L,hL,hpair⟩ :=
    qPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨C,hC,N₀,havg⟩ := hfixed r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨CA,hCA,C,Cs*L,hC,mul_nonneg hCs hL,N₀,?_⟩
  intro N hN H M hR t ht b hb keep I₂ p q hp hp1 hp2 hpq hIp hIq
    ζ hζ r hrr h hh ξ hξ hξ' P hP hP' Achoice scoreAt orient u₀ hw₀ hu₀t hwin
  rcases le_total b 1 with hb1 | hb1
  case inr => exact qasm_mean_le_large hψ ha₀ hb1
  have hN1 : (1 : ℝ) < N := by linarith [(regime_basic hκ hR).1]
  have hu₀ := (le_max_right _ _).trans hw₀
  have hμ : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  let D := h / ((N : ℝ)-1) * (h * (Cs*L*b⁻¹ * (r^(-(1+s+1)) *
    afieldBndU CA K₀ δ H M (alpha d e) N)))
  have hD : ∀ Y, |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (keep \ pairSet q)
      ξ P Achoice scoreAt orient I₂ Y p.1 p.2| ≤ D := by
    intro Y
    have hV : ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y p.1 p.2 t Achoice‖ ≤
        afieldBndU CA K₀ δ H M (alpha d e) N := hA κ K₀ δ H M N hκ hR t ht I₂ Y p.1 p.2 Achoice
    refine (hpair r₀ M δ H (alpha d e) r b h u₀ t ζ N (keep \ pairSet q) I₂ ξ P
      Achoice scoreAt orient Y p.1 p.2 hrr.1 hrr.2 hb hh.le hN1 hξ' hP' ht hu₀ hu₀t).trans ?_
    unfold D
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hh.le (sub_nonneg.mpr hN1.le))
    have hrp := hrr.1
    have hV0 := (norm_nonneg _).trans hV
    refine (mul_le_mul_of_nonneg_right hwin (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [show Cs*L*b⁻¹ * (r^(-(1+s+1)) * afieldBndU CA K₀ δ H M (alpha d e) N) =
      Cs*b⁻¹ * (L*r^(-(1+s+1)) * afieldBndU CA K₀ δ H M (alpha d e) N) by ring]
    gcongr
  obtain ⟨G,B,hGm,hG,hGe,hF⟩ := q_time_exchange hd hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ
    hψ hαs hr₀ hκ hR ht hb hrr hu₀ hu₀t h ζ (keep \ pairSet q) I₂ hξ hξ' hP hP'
    Achoice scoreAt orient p.1 p.2
  let Y := (N : ℝ)^(-(1/2 : ℝ)) * H^(-e)
  let V := (N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e)) + r * H^e
  have hw := havg N hN H M hR t ht b ⟨hb,hb1⟩ keep I₂ p q hp hp1 hp2 hpq hIp hIq
    ζ hζ r hrr ξ hξ hξ' P hP hP' Achoice scoreAt orient
  have heq : C * ((N : ℝ)-1)⁻¹ * h^2 * r^(rho d e - 1) * Y * V =
      h / ((N : ℝ)-1) * h * (C * r^(rho d e - 1) * Y * V) := by ring
  rw [heq]
  refine qasm_cmean_exterior (densAt f t) (p := p) hp hu₀t hh hwin hGm hG hD hF
    (E := {Z | GoodEvent 1 e r₀ δ H M Zf t keep Z}) ?_
  intro u hu
  have he := hGe u ⟨hu₀.trans hu.1.le,hu.2.trans ht.2⟩
  simp_rw [he]
  exact hw u ⟨hw₀.trans hu.1.le,hu.2⟩

#print axioms qasm_mean_le_of_fixed
end KineticRiesz.Impl.LaneC.PropGradientAux
