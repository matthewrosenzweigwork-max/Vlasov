module
public import KRStatements13
public import KineticRiesz.Frozen.LaneC.Sec2.LemPair

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR13
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR13
end
end

section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR13.LaneC.Sec2
open PalomarKR13 PalomarKR13.Exponents
variable {d : ℕ}
open Classical in
/-- lem:pair (l.1308-1321). Standing hypotheses: those of thm:main (l.233-252) with the witness
`a₀` of eq:length; `f, Φ` any class solution on `[0,T]` and `Z` its two-time flow (A's
`vlasovTwoTimeFlowOn_existsUnique_of_class`). Parameter order of choice: eq:table (l.1196-1198),
`κ` (l.1234), `h₀` and `r₀` (l.1200-1201), large `N` (C-1). -/
theorem lem_pair (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (hT0 : 0 < (T : ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ rbar →
      (N : ℝ) ^ (-c₁) ≤ (2 : ℝ) ^ (-(n : ℝ)) →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∃ P : Phase d × Phase d → ℝ → Phase d × Phase d,
        IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P ∧
        (∀ P', IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P' →
          ∀ zz, ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t, P' zz u = P zz u) ∧
        -- eq:B2
        eLpNorm (pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) +
          ENNReal.ofReal (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) *
          eLpNorm (pairA K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e *
            Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) ∧
        -- eq:rows
        (∀ z : Phase d,
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z, z')) 2 (densAt f t) +
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z', z)) 2 (densAt f t) ≤
          ENNReal.ofReal (C * (aAt a₀ Z t z + bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ *
            ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e * Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a))) ∧
        -- supremum bound with the velocity cutoff (first range)
        ((N : ℝ) ^ (-c₀) ≤ (2 : ℝ) ^ (-(n : ℝ)) → ∀ zz : Phase d × Phase d,
          |pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t true P zz| ≤
          C * ((2 : ℝ) ^ (-(n : ℝ))) ^ (1 - alpha d e) / lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) ∧
        -- a.e. differentiability in the endpoint velocities (meaning of ∇_{v₁,v₂} in eq:Bp)
        (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
          pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (withVel zz vv)) (zz.1.2, zz.2.2)) ∧
        -- eq:Bp
        (∀ p ∈ Ioo (1 : ℝ) 2,
          eLpNorm (fun zz => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            ((h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) / (2 : ℝ) ^ (-(n : ℝ)) +
              bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0))))) ∧
        -- eq:Bp without h/r when only differentiating the score (second range)
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) → ∀ p ∈ Ioo (1 : ℝ) 2,
          (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
            ∫ u in (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0)..t,
              (1 - (t - u) / (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) *
              inner ℝ (Kr K χ ((2 : ℝ) ^ (-(n : ℝ))) ((P zz u).1.1 - (P zz u).2.1))
                (ψ (aAt a₀ Z u (P (withVel zz vv) u).1 / bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) •
                  velScore (f u) (P (withVel zz vv) u).1)) (zz.1.2, zz.2.2)) ∧
          eLpNorm (fun zz => ‖pairBScoreDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0)))) :=
  by
    have hT' : ENNReal.ofReal T < KineticRiesz.vlasovTStar K w f₀ := by simpa only [PalomarKR13.tstar_eq] using hT
    have hf' : KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := (PalomarKR13.weighted_iff K w f₀ T f Φ).mp hf
    exact KineticRiesz.LaneC.Sec2.lem_pair hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ a₀ Ca ha₀ T hT0 hT' χ hχ ψ hψ f Φ hf' Z hZ
end PalomarKR13.LaneC.Sec2
end
end
