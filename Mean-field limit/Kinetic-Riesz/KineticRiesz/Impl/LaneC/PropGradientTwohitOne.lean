module

public import KineticRiesz.Impl.LaneC.PropGradientTree

/-!
# eq:twohit, first conjunct (source l.2031-2035): the single-hit bound

`one_hit`: the first-hit estimate `∫ 1_hit ω² ≤ C rad^d` for a shifted hit with the integrated endpoint `j`,
obtained from the staged S6 `tree_estimate` with one edge (`m = 1`, child `j`, root `i`).
`twohit_le_one_hit`: dropping the second indicator. Consumer: `two_hit` (eq:twohit, prop:gradient G5).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The single shifted hit, from `tree_estimate` with one edge. -/
theorem one_hit (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (ext : Finset (Fin N)) (Z : Config d N), GoodEvent 1 e r₀ δ H M Zf t ext Z →
      ∀ (i j : Fin N), i ≠ j → j ∉ ext →
      ∀ (src : Finset (Fin N)), (src \ ext).card ≤ 10 →
      ∀ (kind : HitKind) (u rad : ℝ), 0 < rad → rad ≤ 3 → kind ≠ Sum.inl () →
      (∀ ζ, kind = Sum.inr (Sum.inl ζ) → ζ ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (0 : ℝ) t ∧ t - u ≤ τ₀) →
      (kind = Sum.inr (Sum.inr ()) → u ∈ Icc (max (t - H) 0) t) →
      ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
          (closedBall (0 : Pos d) rad).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf src kind (Function.update Z j z) j i t u) ≤
        ENNReal.ofReal (C * rad ^ d) := by
  intro δ hδ0 hδ1
  obtain ⟨τ₀, hτ₀, C, hC, N₀, hmain⟩ := tree_estimate hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC, N₀, ?_⟩
  intro N hN H M hR t ht ext Z hG i j hij hj src hsrc kind u rad hrad0 hrad3 hk hvel hpos
  have hmix : (∀ (_n : Fin 1) ζ, kind ≠ Sum.inr (Sum.inl ζ)) ∨ ∀ _n : Fin 1, kind ≠ Sum.inr (Sum.inr ()) := by
    rcases kind with _ | ζ | _
    · exact absurd rfl hk
    · exact Or.inr fun _ h => by simp at h
    · exact Or.inl fun _ ζ h => by simp at h
  have hcard : (Finset.univ.image (fun _ : Fin 1 => j) ∪ Finset.univ.image (fun _ : Fin 1 => i)).card ≤ 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 1))) (f := fun _ : Fin 1 => j)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 1))) (f := fun _ : Fin 1 => i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have key := hmain N hN H M hR t ht ext Z hG 1 (by norm_num) (fun _ => j) (fun _ => i) (fun _ => kind)
    (fun _ => src) (fun _ => u) (fun _ => rad) (fun a b _ => Subsingleton.elim a b) hcard
    (fun _ => Or.inl fun _ => Ne.symm hij) (fun _ => hj) (fun _ => hsrc) (fun _ => ⟨hrad0, hrad3⟩)
    (fun _ h => absurd h hk) (fun _ ζ h => hvel ζ h) (fun _ h => hpos h) hmix
  have himg : (Finset.univ.image (fun _ : Fin 1 => j)) = {j} := by
    ext k; simp [eq_comm]
  rw [himg, lmarginal_singleton] at key
  simpa only [Finset.univ_unique, Finset.prod_singleton, Function.update_self] using key

/-- Dropping the second indicator. -/
theorem twohit_le_one_hit (F : Phase d → ℝ≥0∞) (a b : Phase d → Pos d) (rad : ℝ) :
    ∫⁻ z, F z * (closedBall (0 : Pos d) rad).indicator 1 (a z) *
        (closedBall (0 : Pos d) rad).indicator 1 (b z) ≤
      ∫⁻ z, F z * (closedBall (0 : Pos d) rad).indicator 1 (a z) := by
  refine lintegral_mono fun z => ?_
  have hb : (closedBall (0 : Pos d) rad).indicator (1 : Pos d → ℝ≥0∞) (b z) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) (b z) |>.trans (le_refl _)
  calc F z * (closedBall (0 : Pos d) rad).indicator 1 (a z) *
        (closedBall (0 : Pos d) rad).indicator 1 (b z)
      ≤ F z * (closedBall (0 : Pos d) rad).indicator 1 (a z) * 1 := by gcongr
    _ = _ := mul_one _

end KineticRiesz.Impl.LaneC.PropGradientAux
