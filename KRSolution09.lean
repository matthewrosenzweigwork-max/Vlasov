module
public import KRStatements09
public import KineticRiesz.Frozen.LaneC.Sec2.PropGradient
public import KineticRiesz.Frozen.LaneC.Sec2.LemFieldderV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR09
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR09
end
end


section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- prop:gradient (l.2478-2503). `del` = the deleted labels (at most two, normalizations kept); in the
third range the deleted labels may instead be retained as arbitrary fixed sources `Zfix` in the
shifts (`retain`). `P` deterministic bounded (normalized `‖P‖ ≤ 1`; `Q` is linear in `P`). -/
theorem prop_gradient (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ, ∃ γ > (0 : ℝ),
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ del : Finset (Fin N), del.card ≤ 2 →
      ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let u₀ : ℝ := max (t - h) 0
        let keep : Finset (Fin N) := Finset.univ \ del
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        let Zp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
        let Bp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
        let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
        ((N : ℝ) ^ (-c₁) ≤ r →
          ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
            (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool, ∀ ζ ∈ Icc (0 : ℝ) 1,
            eLpNorm (Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient) 2
                (densAtN f t N) ≤ ENNReal.ofReal (C * Dp * (Λ + Bp + r * H ^ e)) ∧
              C * Dp * (Λ + Bp + r * H ^ e) ≤ C * (N : ℝ) ^ (-γ)) ∧
        (r < (N : ℝ) ^ (-c₁) → ∀ retain : Bool, ∀ Zfix : Config d N,
            eLpNorm (fun Z => Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep
                (if retain then Finset.univ else keep) ξ (fun k => if k ∈ del then Zfix k else Z k)) 2
                (densAtN f t N) ≤
              ENNReal.ofReal (C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ))) ∧
            C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ)) ≤ C * (N : ℝ) ^ (-γ)) :=
  by
    first | exact KineticRiesz.LaneC.Sec2.prop_gradient | (apply KineticRiesz.LaneC.Sec2.prop_gradient <;> assumption) | (simp only [PalomarKR09.weighted_iff, PalomarKR09.tstar_eq] at *; apply KineticRiesz.LaneC.Sec2.prop_gradient <;> assumption)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- lem:fieldder v2 (FREEZE-9, Q-F30 fidelity re-freeze: position shift only in the third range) (l.2189-2197). `P_i = U_i^{ij}` in the second range, `E_i^{ij}(u)/τ`, `τ = t-u > 0`,
in the third. `I` is any hit (l.2140), `S_{ij} = σ_t[b](z_i)^{l_i} σ_t[b](z_j)^{l_j}` with
`0 ≤ l_i, l_j ≤ 2` (`l = 0` is the choice `S = 1`). Expectation under `P_t` (l.1216). -/
theorem lem_fieldder_v2 (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let Pf : Config d N → Pos d := fun Z =>
          if (N : ℝ) ^ (-c₁) ≤ r then Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t
          else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u
        (∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N,
          DifferentiableAt ℝ (fun v : Pos d => Pf (Function.update Z k ((Z k).1, v))) (Z k).2) ∧
        ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
            H ^ 2 / N * (r + (t - u)) ^ (-α) + 1 / N)) :=
  by
    first | exact KineticRiesz.LaneC.Sec2.lem_fieldder_v2 | (apply KineticRiesz.LaneC.Sec2.lem_fieldder_v2 <;> assumption) | (simp only [PalomarKR09.weighted_iff, PalomarKR09.tstar_eq] at *; apply KineticRiesz.LaneC.Sec2.lem_fieldder_v2 <;> assumption)
end PalomarKR09.LaneC.Sec2
end
end
