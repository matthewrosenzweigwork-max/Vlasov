module

public import KineticRiesz.Impl.LaneA.LemEstPicGap
public import KineticRiesz.Impl.LaneA.LemEstPicField

/-!
# lem:est LE-8f-3 (author A): C¹ closeness of the Picard image, in exponential envelopes

Workers/A/notes/LE8_ROUTE.txt, 8f-3. Let `Y` be a flow family with the four LE-8c flow clauses for the fields `G i`.
Suppose every field is `a e^{b t}`-close to the reference field `E` in the Lipschitz-gap sense (D1). Then the Picard
image `compField s f₀ ω Y` is `C_f Γ(t)`-close to `E` in the same sense, where `Γ(t) = a e^{b t} / (b - (2 + AE1 + AE2))`
and
  `C_f = (∑ |ω_j|) ((2 c (1 + AE2) ℓ Af1 + 2 Af2) fieldConst(Rf + 2) + 2 Af1 fieldConst(Rf + 1))`.
`C_f` depends only on the reference data and the weights. It does not depend on `a` or `b`. So 8h closes the invariance
`U1(ρ)` by taking `b ≥ 2 + AE1 + AE2 + 2 C_f`.
Chain: the forward gaps of `Y j 0 ·` against `Φ` (`LemEstPicGap`), then the density gap through the inverse map `Y j t 0`
(`LemEstC1Gap.dens_gap_lip`, with `f_t ∘ Φ_t = f₀`), then the field gap (`LemEstPicField.field_gap_gen`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicClose

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEstC1Gap KineticRiesz.Impl.LaneA.LemEstPicGap

variable {d : ℕ}

/-- **LE-8f-3.** One Picard step keeps Lipschitz-gap closeness to the reference field, with factor `C_f / (b - K)`. -/
theorem pic_close (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {f₀ : Phase d → ℝ} (hf₀m : Measurable f₀) (hf₀0 : ∀ z, 0 ≤ f₀ z) (ω : Fin n → ℝ) {T : ℝ}
    {Y : Fin n → ℝ → ℝ → Phase d → Phase d} {G : Fin n → ℝ → Pos d → Pos d}
    (hid : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id)
    (hcomp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T,
      Y i u w ∘ Y i t u = Y i t w)
    (hcont : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y i t u))
    (hode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u)
    {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {DE : ℝ → Pos d → Pos d →L[ℝ] Pos d}
    {ft : ℝ → Phase d → ℝ} {Df : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    {AE1 AE2 Af1 Af2 Bf Rf ℓ c a b : ℝ}
    (hAE1 : 0 ≤ AE1) (hAE2 : 0 ≤ AE2) (hAf2 : 0 ≤ Af2) (hℓ0 : 0 ≤ ℓ) (hc0 : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 3 + AE1 + AE2 ≤ b) (hsmall : a * Real.exp (b * T) ≤ 1)
    (hsmall2 : c * ((1 + AE2) * ℓ * a * Real.exp (b * T)) ≤ 1 / 2)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (DE t x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖DE t x‖ ≤ AE1)
    (hE2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖DE t x - DE t x'‖ ≤ AE2 * ‖x - x'‖)
    (hftm : ∀ t ∈ Icc (0 : ℝ) T, Measurable (ft t)) (hft0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ ft t y)
    (hftd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, HasFDerivAt (ft t) (Df t y) y)
    (hf1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ‖Df t y‖ ≤ Af1)
    (hf2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y y', ‖Df t y - Df t y'‖ ≤ Af2 * ‖y - y'‖)
    (hftB : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≤ Bf)
    (hftR : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hY : ∀ t ∈ Icc (0 : ℝ) T, ∀ w, ft t (Φ t w) = f₀ w)
    (hE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      E t x = (∑ j, ω j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)))
    (hℓ : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖Φ t w - Φ t w'‖ ≤ ℓ * ‖w - w'‖)
    (hco : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖w - w'‖ ≤ c * ‖Φ t w - Φ t w'‖)
    (hW0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G i t x - E t x‖ ≤ a * Real.exp (b * t))
    (hW1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x x',
      ‖(G i t x - E t x) - (G i t x' - E t x')‖ ≤ a * Real.exp (b * t) * ‖x - x'‖) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∀ x, ‖compField s f₀ ω Y t x - E t x‖ ≤
        (∑ j, |ω j|) * ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * (a * Real.exp (b * t) / (b - (2 + AE1 + AE2)))) ∧
      ∀ x x', ‖(compField s f₀ ω Y t x - E t x) - (compField s f₀ ω Y t x' - E t x')‖ ≤
        (∑ j, |ω j|) * ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * (a * Real.exp (b * t) / (b - (2 + AE1 + AE2))) *
          ‖x - x'‖ := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hb0 : 0 < b := by linarith
  have hK1 : 0 < b - (2 + AE1 + AE2) := by linarith
  have hAf10 : 0 ≤ Af1 := (norm_nonneg _).trans (hf1 t ht 0)
  have hW0' : 0 ≤ ∑ j, |ω j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hF1 := fieldConst_nonneg hsd (Rf + 1)
  have hF2 := fieldConst_nonneg hsd (Rf + 1 + 1)
  set Γ := a * Real.exp (b * t) / (b - (2 + AE1 + AE2)) with hΓ
  have hΓ0 : 0 ≤ Γ := div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hK1.le
  set gt := a * Real.exp (b * t) / (b - (1 + AE1)) with hgt
  set lt := (1 + AE2) * ℓ * a * Real.exp (b * t) / (b - (2 + AE1 + AE2)) with hlt
  have hgtΓ : gt ≤ Γ :=
    div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le) hK1 (by linarith)
  have hgt0 : 0 ≤ gt := div_nonneg (mul_nonneg ha (Real.exp_pos _).le) (by linarith)
  have hltΓ : lt = (1 + AE2) * ℓ * Γ := by rw [hlt, hΓ]; ring
  have hlt0 : 0 ≤ lt := by rw [hltΓ]; exact mul_nonneg (mul_nonneg (by linarith) hℓ0) hΓ0
  have hgt1 : gt ≤ 1 := by
    have h1 : gt ≤ a * Real.exp (b * t) := div_le_self (mul_nonneg ha (Real.exp_pos _).le) (by linarith)
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb0.le)) ha).trans hsmall)
  have hclt : c * lt ≤ 1 / 2 := by
    have h1 : lt ≤ (1 + AE2) * ℓ * a * Real.exp (b * t) :=
      div_le_self (by have := Real.exp_pos (b * t); positivity) (by linarith)
    have h2 : (1 + AE2) * ℓ * a * Real.exp (b * t) ≤ (1 + AE2) * ℓ * a * Real.exp (b * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb0.le))
        (by positivity)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hc0).trans hsmall2
  -- forward gaps of every species
  have hfg : ∀ j, ∀ w, ‖Y j 0 t w - Φ t w‖ ≤ gt := fun j w =>
    fwd_gap (P := fun u => Y j 0 u) (Q := Φ) (G := G j) (E := E) hAE1 ha (by linarith)
      (fun z => by simp only [hid j 0 h0, id]) hΦ0 (fun z u hu => hode j z 0 h0 u hu) hΦ
      (fun u hu x x' => lip_of_deriv_bound (hEd u hu) (hE1 u hu) x x') (hW0 j) t ht w
  have hfl : ∀ j, ∀ w w', ‖(Y j 0 t w - Φ t w) - (Y j 0 t w' - Φ t w')‖ ≤ lt * ‖w - w'‖ := fun j =>
    fwd_lipGap (P := fun u => Y j 0 u) (Q := Φ) (G := G j) (E := E) hAE1 hAE2 ha hℓ0 hb hsmall
      (fun z => by simp only [hid j 0 h0, id]) hΦ0 (fun z u hu => hode j z 0 h0 u hu) hΦ hEd hE1 hE2
      (hW0 j) (hW1 j) hℓ t ht
  have hinv : ∀ j y, Y j 0 t (Y j t 0 y) = y := fun j y => by
    have := congrFun (hcomp j t ht 0 h0 t ht) y
    simp only [Function.comp_apply, hid j t ht, id] at this
    exact this
  have hdens : ∀ j y, compDens f₀ Y j t y = ft t (Φ t (Y j t 0 y)) := fun j y => by
    simp only [compDens, hY t ht]
  -- density gaps
  have hdg := fun j y y' => dens_gap_lip (f := ft t) (hftd t ht) hAf2 (hf1 t ht) (hf2 t ht)
    (P := Y j 0 t) (Q := Φ t) (Pinv := Y j t 0) (hinv j) hlt0 hc0 (hco t ht) (hfl j) (hfg j) hclt y y'
  have hsupp : ∀ j y, compDens f₀ Y j t y ≠ 0 → ‖y‖ ≤ Rf + 1 := by
    intro j y hy
    rw [hdens] at hy
    have h1 := hftR t ht _ hy
    have h2 := hfg j (Y j t 0 y)
    rw [hinv] at h2
    have h3 : ‖y‖ ≤ ‖y - Φ t (Y j t 0 y)‖ + ‖Φ t (Y j t 0 y)‖ := by
      have := norm_add_le (y - Φ t (Y j t 0 y)) (Φ t (Y j t 0 y)); simpa using this
    linarith
  have hfg' := LemEstPicField.field_gap_gen hd hs0 hsd f₀ Y ω t (hftm t ht) (hft0 t ht)
    (Bμ := Bf) (Rμ := Rf + 1) (A := Af1 * gt)
    (ℓ := Af1 * (lt * (2 * c)) + Af2 * gt * (1 + lt * (2 * c))) (R := Rf + 1)
    (by positivity)
    (fun j => hf₀m.comp (hcont j t ht 0 h0).measurable) (fun j y => hf₀0 _)
    (fun j y => by
      rw [hdens, abs_of_nonneg (hft0 t ht _)]; exact hftB t ht _)
    hsupp
    (fun j y => by
      have := (hdg j y y).2.2
      rw [Real.norm_eq_abs] at this
      rw [hdens]; exact this)
    (fun j y hy => by
      by_cases h : ft t y = 0
      · exact hsupp j y (by rw [h, sub_zero] at hy; exact hy)
      · linarith [hftR t ht y h])
    (fun j y y' => by
      have := (hdg j y y').2.1
      rw [Real.norm_eq_abs] at this
      rw [hdens, hdens]; exact this)
  obtain ⟨hsup, hlip⟩ := hfg'
  -- the constants
  have hl2c : lt * (2 * c) ≤ 1 := by nlinarith
  have hℓd : Af1 * (lt * (2 * c)) + Af2 * gt * (1 + lt * (2 * c)) ≤
      (2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * Γ := by
    have e1 : Af1 * (lt * (2 * c)) = 2 * c * (1 + AE2) * ℓ * Af1 * Γ := by rw [hltΓ]; ring
    have e2 : Af2 * gt * (1 + lt * (2 * c)) ≤ Af2 * Γ * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgtΓ hAf2) (by linarith) (by positivity)
        (mul_nonneg hAf2 hΓ0)
    nlinarith
  have hAg : Af1 * gt ≤ Af1 * Γ := mul_le_mul_of_nonneg_left hgtΓ hAf10
  refine ⟨fun x => ?_, fun x x' => ?_⟩
  · rw [hE t ht x]
    refine (hsup x).trans ?_
    have h1 : Af1 * gt * fieldConst d s (Rf + 1) ≤
        ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * Γ := by
      have h2 : Af1 * gt * fieldConst d s (Rf + 1) ≤ Af1 * Γ * fieldConst d s (Rf + 1) :=
        mul_le_mul_of_nonneg_right hAg hF1
      have h3 : 0 ≤ (2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) * Γ := by
        positivity
      have h4 : 0 ≤ Af1 * Γ * fieldConst d s (Rf + 1) := by positivity
      nlinarith
    calc (∑ j, |ω j|) * (Af1 * gt * fieldConst d s (Rf + 1))
        ≤ (∑ j, |ω j|) * (((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * Γ) := mul_le_mul_of_nonneg_left h1 hW0'
      _ = _ := by ring
  · rw [hE t ht x, hE t ht x']
    refine (hlip x x').trans ?_
    have hn0 := norm_nonneg (x - x')
    have h1 : (Af1 * (lt * (2 * c)) + Af2 * gt * (1 + lt * (2 * c))) * fieldConst d s (Rf + 1 + 1) +
        2 * (Af1 * gt) * fieldConst d s (Rf + 1) ≤
        ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * Γ := by
      have h2 := mul_le_mul_of_nonneg_right hℓd hF2
      have h3 : 2 * (Af1 * gt) * fieldConst d s (Rf + 1) ≤ 2 * (Af1 * Γ) * fieldConst d s (Rf + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hF1
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h1 hn0
    calc (∑ j, |ω j|) * (((Af1 * (lt * (2 * c)) + Af2 * gt * (1 + lt * (2 * c))) *
          fieldConst d s (Rf + 1 + 1) + 2 * (Af1 * gt) * fieldConst d s (Rf + 1)) * ‖x - x'‖)
        ≤ (∑ j, |ω j|) * ((((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
          2 * Af1 * fieldConst d s (Rf + 1)) * Γ) * ‖x - x'‖) := mul_le_mul_of_nonneg_left h4 hW0'
      _ = _ := by ring

end KineticRiesz.Impl.LaneA.LemEstPicClose
