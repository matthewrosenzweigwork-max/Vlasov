module

public import KineticRiesz.Pro.GradSixDisj

/-! # G6-Q. Orient the two velocity hits and the joining edge.

The score may be at either endpoint of the first pair. The A-field
retains the original first endpoint. The orientation of the second
pair is chosen according to the joining edge, as in PropGradientRemoveD.
-/


set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
theorem q_bridge_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ a c₁ c₂ c₃ p₂ q₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₃ ≠ a → c₂ ≠ c₁ → c₃ ≠ c₁ → c₃ ≠ c₂ →
      (p₂ = a ∨ p₂ = c₁) → (q₂ = c₂ ∨ q₂ = c₃) → a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → c₃ ∉ ext →
      a ∉ del → c₁ ∉ del → c₂ ∉ del → c₃ ∉ del → a ∉ I₂ → c₁ ∉ I₂ → c₂ ∉ I₂ → c₃ ∉ I₂ →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ ρ₁ ρ₂ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - τ₀) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t, ∀ u₃ ∈ Icc (max (t - τ₀) 0) t,
      ∀ scoreAt : Bool,
      ∫⁻ Y, (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
          (zdMap del Zfix Y (if scoreAt then a else c₁)) ^ 2) *
          ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) a c₁ t Achoice‖ₑ ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) a c₁ t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) p₂ q₂
                  t u₂) *
              (closedBall (0 : Pos d) ρ₃).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) c₂ c₃ t u₃))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, h⟩ := q_path3_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨C,hC,N₀,hw⟩ := h r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨C,hC,N₀,?_⟩
  intro N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    a c₁ c₂ c₃ p₂ q₂ h1a h2a h3a h21 h31 h32 hp2 hq2 haE h1E h2E h3E haD h1D h2D h3D haI h1I h2I h3I
    src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ scoreAt
  let ka : ℕ := if scoreAt then 2 else 0
  let kc : ℕ := if scoreAt then 0 else 2
  have ha : ka ≤ 2 := by cases scoreAt <;> simp [ka]
  have hc : kc ≤ 2 := by cases scoreAt <;> simp [kc]
  have hkc : ka + kc = 2 := by cases scoreAt <;> simp [ka,kc]
  have hσ (z : Config d N) : ∀ σ : Phase d → ℝ,
      σ (z a) ^ ka * σ (z c₁) ^ kc = σ (z (if scoreAt then a else c₁)) ^ 2 := by
    intro σ
    cases scoreAt <;> simp [ka,kc]
  rcases hq2 with hq2 | hq2 <;> subst q₂
  · have hh := hw N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
      a c₁ c₂ c₃ p₂ h1a h2a h3a h21 h31 h32 hp2 haE h1E h2E h3E haD h1D h2D h3D haI h1I h2I h3I
      src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ ka kc ha hc
    rw [hkc] at hh
    refine le_trans (le_of_eq ?_) hh
    refine lintegral_congr fun Y => ?_
    rw [hσ (zdMap del Zfix Y) (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)),
      ind_hitDiff_swap src₁ (Sum.inr (Sum.inl ζ) : HitKind) (zdMap del Zfix Y) a c₁ t u₁ ρ₁,
      ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) p₂ c₂ t u₂ ρ₂,
      ind_hitDiff_swap src₃ (Sum.inr (Sum.inl ζ) : HitKind) (zdMap del Zfix Y) c₂ c₃ t u₃ ρ₃, mul_assoc]
  · have hh := hw N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
      a c₁ c₃ c₂ p₂ h1a h3a h2a h31 h21 h32.symm hp2 haE h1E h3E h2E haD h1D h3D h2D haI h1I h3I h2I
      src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ ka kc ha hc
    rw [hkc] at hh
    refine le_trans (le_of_eq ?_) hh
    refine lintegral_congr fun Y => ?_
    rw [hσ (zdMap del Zfix Y) (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)),
      ind_hitDiff_swap src₁ (Sum.inr (Sum.inl ζ) : HitKind) (zdMap del Zfix Y) a c₁ t u₁ ρ₁,
      ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) p₂ c₃ t u₂ ρ₂, mul_assoc]

#print axioms q_bridge_pi_zd

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
theorem q_disj_pi_zd_nat (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ a c₁ c₂ c₃ : Fin N, c₁ ≠ a → c₂ ≠ a → c₃ ≠ a → c₂ ≠ c₁ → c₃ ≠ c₁ → c₃ ≠ c₂ →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → c₃ ∉ ext →
      a ∉ del → c₁ ∉ del → c₂ ∉ del → c₃ ∉ del → a ∉ I₂ → c₁ ∉ I₂ → c₂ ∉ I₂ → c₃ ∉ I₂ →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ ρ₁ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - τ₀) 0) t, ∀ u₃ ∈ Icc (max (t - τ₀) 0) t,
      ∀ scoreAt : Bool,
      ∫⁻ Y, (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
          (zdMap del Zfix Y (if scoreAt then a else c₁)) ^ 2) *
          ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) a c₁ t Achoice‖ₑ ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) a c₁ t u₁) *
              (closedBall (0 : Pos d) ρ₃).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) c₂ c₃ t u₃))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₃ ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, h⟩ := q_disj_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨C,hC,N₀,hw⟩ := h r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨C,hC,N₀,?_⟩
  intro N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    a c₁ c₂ c₃ h1a h2a h3a h21 h31 h32 haE h1E h2E h3E haD h1D h2D h3D haI h1I h2I h3I
    src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₃ hρ₁ hρ₁3 hρ₃ hρ₃3 u₁ hu₁ u₃ hu₃ scoreAt
  let ka : ℕ := if scoreAt then 2 else 0
  let kc : ℕ := if scoreAt then 0 else 2
  have ha : ka ≤ 2 := by cases scoreAt <;> simp [ka]
  have hc : kc ≤ 2 := by cases scoreAt <;> simp [kc]
  have hkc : ka + kc = 2 := by cases scoreAt <;> simp [ka,kc]
  have hσ (z : Config d N) : ∀ σ : Phase d → ℝ,
      σ (z a) ^ ka * σ (z c₁) ^ kc = σ (z (if scoreAt then a else c₁)) ^ 2 := by
    intro σ
    cases scoreAt <;> simp [ka,kc]
  have hh := hw N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    a c₁ c₂ c₃ h1a h2a h3a h21 h31 h32 haE h1E h2E h3E haD h1D h2D h3D haI h1I h2I h3I
    src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₃ hρ₁ hρ₁3 hρ₃ hρ₃3 u₁ hu₁ u₃ hu₃ ka kc ha hc
  rw [hkc] at hh
  refine le_trans (le_of_eq ?_) hh
  refine lintegral_congr fun Y => ?_
  rw [hσ (zdMap del Zfix Y) (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)),
    ind_hitDiff_swap src₁ (Sum.inr (Sum.inl ζ) : HitKind) (zdMap del Zfix Y) a c₁ t u₁ ρ₁,
    ind_hitDiff_swap src₃ (Sum.inr (Sum.inl ζ) : HitKind) (zdMap del Zfix Y) c₂ c₃ t u₃ ρ₃, mul_assoc]

#print axioms q_disj_pi_zd_nat

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
