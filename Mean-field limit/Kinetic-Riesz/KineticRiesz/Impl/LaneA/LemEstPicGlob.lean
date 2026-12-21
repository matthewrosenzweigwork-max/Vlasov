module

public import KineticRiesz.Impl.LaneA.LemEstPicInv
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.LemEstPicContr
public import KineticRiesz.Impl.LaneAH.LemEstContract

/-!
# lem:est LE-8h-2i (author A): the global Picard solution (8h-2 assembly)

`pic_global`: under the numeric conditions of the invariance step 2g (`pic_inv`) and the contraction condition
`W Λ fc(Rf+1) e^{(1+Cg)T} < b` (`Cg = 1 + AE1 + 1`), and given one member `F0` of the class, the Picard map has a fixed
point `F*` in the class (`LemEstPicFix.pic_fixed`). Its flows `Ψ = picY T (picG ζ S F*)` satisfy the four flow clauses of
`IsCompFlow` with the field `ζ S_i + compField s f₀ ω Ψ u` (the fixed-point identity on `[0,T]`), and the `regular` clause
(`C²` densities with uniform `D^k` bounds, `k ≤ 2`, and support radius `Rf + 1`). The ingredients:
- invariance: 2g `pic_inv`;
- contraction: 2h `pic_contr_of_helpers` with AH's 8g `le8g_contract_holds` (LaneAH.LemEstContract; byte-identical
  statement to `LemEstPicPrem.le8g_contract`, interface 057099be), so this file has no helper premise;
- closedness (C-4): 2a `picClass_closed`;
- `regular`: AH's 8d `le8d_hier` on the species flows (2g `class_phase8d`), `LemEstC2Field.comp_C2_bounds`.
Constants (C-2): the `C` of `pic_inv` depends only on `AE1, T`; all other conditions are numeric hypotheses, discharged
in the choice order by the export 8i. The start point `F0` is supplied by 8i (2j: the clamped reference field).
`inPicClass_zero` is a non-vacuity instance of the class (zero reference field, zero field).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicGlob

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.Holtsmark
  KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.LemEstPicMap KineticRiesz.Impl.LaneA.LemEstPicInv

variable {d : ℕ}

/-- AH's 8g in the form of the premise of 2h. -/
theorem le8g_premise : LemEstPicPrem.le8g_contract := by
  have h := _root_.le8g_contract_holds
  unfold _root_.le8g_contract at h
  unfold LemEstPicPrem.le8g_contract
  exact h

/-- **LE-8h-2i.** Global Picard solution with the flow clauses and the `regular` clause of `IsCompFlow`. -/
theorem pic_global (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {T AE1 : ℝ} (hT : 0 ≤ T)
    (hAE1 : 0 ≤ AE1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {f₀ : Phase d → ℝ} (ω : Fin n → ℝ) {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d}
      {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {ft : ℝ → Phase d → ℝ}
      {AE2 Af1 Af2 Bf Rf ℓ c H₁ H₂ H₃ σ σS σ₂ σ₃ a₂ a₃ b Af0 : ℝ} {Λ : ℝ≥0} {F0 : ℝ → Pos d → Pos d},
      PicRef s f₀ T Φ E ft AE1 AE2 Af1 Af2 Bf Rf ℓ c → PicSelf ζ S σS σ₂ σ₃ →
      ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) → (∀ z, ‖fderiv ℝ f₀ z‖ ≤ H₁) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ H₂) →
      0 ≤ H₃ → (∀ z z', ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) z'‖ ≤ H₃ * ‖z - z'‖) →
      LipschitzWith Λ f₀ → (∀ z, |f₀ z| ≤ Af0) →
      (∑ j, ω j) = 1 → 0 ≤ σ → 0 ≤ a₂ → 0 ≤ a₃ → σS ≤ 1 →
      3 + AE1 + AE2 ≤ b →
      (σS + σ) * Real.exp (b * T) ≤ 1 →
      c * ((1 + AE2) * ℓ * (σS + σ) * Real.exp (b * T)) ≤ 1 / 2 →
      (∑ j, |ω j|) * ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
        2 * Af1 * fieldConst d s (Rf + 1)) * (σS + σ) ≤ σ * (b - (2 + AE1 + AE2)) →
      (∑ j, |ω j|) * ((H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * Real.exp (max 1 (1 + AE1 + 1) * T) +
        H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₂ →
      (∑ j, |ω j|) * ((H₃ * Real.exp (max 1 (1 + AE1 + 1) * T) ^ 3 +
          3 * H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fieldConst d s (Rf + 1 + 1) +
        2 * (H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * Real.exp (max 1 (1 + AE1 + 1) * T) +
          H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₃ →
      (∑ j, |ω j|) * ((Λ : ℝ) * fieldConst d s (Rf + 1)) * Real.exp ((1 + (1 + AE1 + 1)) * T) < b →
      InPicClass T E σ a₂ a₃ b F0 →
      ∃ Ψ : Fin n → ℝ → ℝ → Phase d → Phase d,
        (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Ψ i t t = id) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Ψ i u w ∘ Ψ i t u = Ψ i t w) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Ψ i t u)) ∧
        (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt (fun u' => Ψ i t u' z)
            ((Ψ i t u z).2, ζ (Ψ i t u z).1 • S i (Ψ i t u z).1 + compField s f₀ ω Ψ u (Ψ i t u z).1)
            (Icc 0 T) u) ∧
        ∃ B R : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
          ContDiff ℝ 2 (compDens f₀ Ψ i t) ∧
          (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k (compDens f₀ Ψ i t) z‖ ≤ B) ∧
          ∀ z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨C, hC0, hinv⟩ := pic_inv hd hs0 hsd hT hAE1
  refine ⟨C, hC0, ?_⟩
  intro n f₀ ω ζ S Φ E ft AE2 Af1 Af2 Bf Rf ℓ c H₁ H₂ H₃ σ σS σ₂ σ₃ a₂ a₃ b Af0 Λ F0 hR hSf hf₀2 hf₀0 hH₁ hH₂
    hH₃0 hH₃ hΛ hAf0 hω hσ ha₂ ha₃ hσS1 hb hsmall hsmall2 hclose hd2c hd3c hκb hF0
  have hb0 : 0 < b := by linarith [hR.hAE2]
  set U : Set (ℝ → Pos d → Pos d) := {F | InPicClass T E σ a₂ a₃ b F} with hU
  have hinvU : ∀ F ∈ U, picT s f₀ ω ζ S T F ∈ U := fun F hF =>
    hinv ω hR hSf hf₀2 hf₀0 hH₁ hH₂ hH₃0 hH₃ hω hσ ha₂ ha₃ hσS1 hb hsmall hsmall2 hclose hd2c hd3c hF
  set Cg : ℝ := 1 + AE1 + 1 with hCg
  have hCg0 : 0 ≤ Cg := by linarith
  set κ : ℝ := (∑ j, |ω j|) * ((Λ : ℝ) * fieldConst d s (Rf + 1)) * Real.exp ((1 + Cg) * T) / b with hκ
  have hW : 0 ≤ ∑ j, |ω j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsd' : s + 1 < (d : ℝ) := hsd
  have hfc0 := fieldConst_nonneg hsd' (Rf + 1)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hb0]; exact hκb
  have hcontr : ∀ F ∈ U, ∀ F' ∈ U, ∀ A : ℝ, 0 ≤ A →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖F u x - F' u x‖ ≤ A * Real.exp (b * u)) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖picT s f₀ ω ζ S T F t x - picT s f₀ ω ζ S T F' t x‖ ≤
        κ * A * Real.exp (b * t) := by
    intro F hF F' hF' A hA hgap t ht x
    obtain ⟨hspec, hlip, -, -, hsupp⟩ := class_facts hT hAE1 hR hSf hσ hσS1 hb hsmall hF
    obtain ⟨hspec', -, -, -, hsupp'⟩ := class_facts hT hAE1 hR hSf hσ hσS1 hb hsmall hF'
    refine (LemEstPicContr.pic_contr_of_helpers le8g_premise hd hs0 hsd hf₀2.continuous.measurable hAf0 hΛ ω
      hCg0 hA hb0 hspec hspec' hlip hsupp hsupp' hgap t ht x).trans (le_of_eq ?_)
    rw [hκ]
    ring
  have hD0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖picT s f₀ ω ζ S T F0 t x - F0 t x‖ ≤ (2 * σ) * Real.exp (b * t) := by
    intro t ht x
    have h1 := (hinvU F0 hF0).gap0 t ht x
    have h2 := hF0.gap0 t ht x
    calc ‖picT s f₀ ω ζ S T F0 t x - F0 t x‖ = ‖(picT s f₀ ω ζ S T F0 t x - E t x) - (F0 t x - E t x)‖ := by
          congr 1; abel
      _ ≤ ‖picT s f₀ ω ζ S T F0 t x - E t x‖ + ‖F0 t x - E t x‖ := norm_sub_le _ _
      _ ≤ σ * Real.exp (b * t) + σ * Real.exp (b * t) := add_le_add h1 h2
      _ = (2 * σ) * Real.exp (b * t) := by ring
  have hclosed : ∀ (Fs : ℕ → ℝ → Pos d → Pos d) (F : ℝ → Pos d → Pos d), (∀ k, Fs k ∈ U) →
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs k t x - F t x‖ ≤ ε) →
      ∃ F' ∈ U, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, F' t x = F t x := by
    intro Fs F hFs hconv
    obtain ⟨h1, h2⟩ := picClass_closed hT hb0.le ha₂ ha₃ Fs F hFs hconv
    exact ⟨_, h1, h2⟩
  obtain ⟨Fs, hFsU, hfix⟩ := LemEstPicFix.pic_fixed U (picT s f₀ ω ζ S T) hκ0 hκ1 (by linarith) hF0 hinvU
    hcontr hD0 hclosed
  have hFs : InPicClass T E σ a₂ a₃ b Fs := hFsU
  obtain ⟨hspec, -, -, -, hsupp⟩ := class_facts hT hAE1 hR hSf hσ hσS1 hb hsmall hFs
  obtain ⟨hid, hcomp, hcont, hode, -⟩ := hspec
  set Ψ := picY T (picG ζ S Fs) with hΨ
  -- `regular`: 8d on the species flows
  have hL : 0 ≤ max 1 (1 + AE1 + 1) := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨C', hC'0, hC'⟩ := le8d_hier (max 1 (1 + AE1 + 1)) T hL hT
  set ℓ' : ℝ := Real.exp (max 1 (1 + AE1 + 1) * T) with hℓ'
  set M : ℝ := C' * (σ₂ + a₂) * Real.exp (b * T) / b with hM
  have hσ₂ := hSf.hσ₂
  have hσ₃ := hSf.hσ₃
  have hM0 : 0 ≤ M := by positivity
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hsp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (Ψ i t 0) ∧ (∀ z, ‖fderiv ℝ (Ψ i t 0) z‖ ≤ ℓ') ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (Ψ i t 0)) z‖ ≤ M := by
    intro i t ht
    obtain ⟨H, D, D2, L2, h1, h2, hY, hd2, hd3⟩ :=
      class_phase8d hT hAE1 hR hSf hσ hσS1 ha₂ ha₃ hb hsmall hFs i
    obtain ⟨hc2, hb2, -⟩ := hC' H D D2 L2 (Ψ i) b (σ₂ + a₂) (σ₃ + a₃) (by linarith [hR.hAE2]) (by linarith)
      (by linarith) h1 h2 hY hd2 hd3 t ht
    refine ⟨hc2, fun z => ?_, fun z => (hb2 z).trans ?_⟩
    · refine ((h1.base_theory hY ht).2.1 0 h0T z).trans (Real.exp_le_exp.2 ?_)
      rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hL
    · rw [hM]
      gcongr
      exact ht.2
  have hH₁0 : 0 ≤ H₁ := le_trans (by positivity) (hH₁ 0)
  refine ⟨Ψ, hid, hcomp, hcont, fun i z t ht u hu => ?_, max Af0 (max (H₁ * ℓ') (H₂ * ℓ' * ℓ' + H₁ * M)), Rf + 1,
    fun i t ht => ?_⟩
  · have h := hode i z t ht u hu
    have e : picG ζ S Fs i u (Ψ i t u z).1 =
        ζ (Ψ i t u z).1 • S i (Ψ i t u z).1 + compField s f₀ ω Ψ u (Ψ i t u z).1 := by
      simp only [picG]
      rw [← hfix u hu (Ψ i t u z).1]
      simp only [picT, clampT_of_mem hu, hΨ]
    rw [e] at h
    exact h
  · obtain ⟨hc2, hd1, hd2⟩ := hsp i t ht
    have hcd : compDens f₀ Ψ i t = fun z => f₀ (Ψ i t 0 z) := rfl
    have hb12 := fun z => LemEstC2Field.comp_C2_bounds hf₀2 hH₁ hH₂ (hc2.of_le (by norm_num)) hM0 hd1
      (LemEstPicOrder2.lip_of_d2 hc2 hd2) z
    refine ⟨hcd ▸ hf₀2.comp hc2, fun k hk z => ?_, fun z hz => hsupp i t ht z hz⟩
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, hcd, Real.norm_eq_abs]
      exact (hAf0 _).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one, hcd]
      exact (hb12 z).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hcd]
      exact (hb12 z).2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Non-vacuity of the class: the zero field is in the class of the zero reference field. -/
theorem inPicClass_zero {T σ a₂ a₃ b : ℝ} (hσ : 0 ≤ σ) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    InPicClass T (fun _ _ => (0 : Pos d)) σ a₂ a₃ b (fun _ _ => (0 : Pos d)) := by
  have hz1 : fderiv ℝ (fun _ : Pos d => (0 : Pos d)) = 0 := by
    funext x; exact fderiv_const_apply (0 : Pos d)
  have hz2 : fderiv ℝ (fderiv ℝ (fun _ : Pos d => (0 : Pos d))) = 0 := by
    rw [hz1]; funext x; exact fderiv_const_apply (0 : Pos d →L[ℝ] Pos d)
  refine ⟨fun r => rfl, fun r => contDiff_const, fun t _ x => ?_, fun t _ x x' => ?_, fun t _ x => ?_,
    fun t _ x x' => ?_, continuousOn_const⟩
  · simp only [sub_self, norm_zero]; positivity
  · simp only [sub_self, norm_zero]; positivity
  · rw [hz2]
    show ‖(0 : Pos d →L[ℝ] Pos d →L[ℝ] Pos d)‖ ≤ _
    rw [ContinuousLinearMap.opNorm_zero]
    positivity
  · rw [hz2]
    refine (norm_sub_le (E := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) _ _).trans ?_
    show ‖(0 : Pos d →L[ℝ] Pos d →L[ℝ] Pos d)‖ + ‖(0 : Pos d →L[ℝ] Pos d →L[ℝ] Pos d)‖ ≤ _
    rw [ContinuousLinearMap.opNorm_zero, add_zero]
    positivity

end KineticRiesz.Impl.LaneA.LemEstPicGlob
