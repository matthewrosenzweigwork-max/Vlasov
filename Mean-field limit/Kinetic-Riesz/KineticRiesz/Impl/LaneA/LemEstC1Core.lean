module

public import KineticRiesz.Impl.LaneA.LemEstGronwall
public import KineticRiesz.Impl.LaneA.LemEstC1Gap
public import KineticRiesz.Impl.LaneA.LemEstFieldLip
public import KineticRiesz.Impl.LaneA.LemEstForce

/-!
# lem:est LE-9b, part 2e core (author A): uniform C¹ closeness of the comparison flows

Hypotheses-on-reference form (like `LemEstCloseCore.compFlow_close`). For a comparison flow `Ψ` and a reference
flow `Φ` driven by `E_t` (`C^{1,1}` in `x` with constants `AE1, AE2`), the mean field of a nonnegative density
`f_t` (`C^{1,1}` with constants `Af1, Af2`, support radius `R_f`, transported by `Φ`), with `Φ_t` `ℓ`-Lipschitz and
`c`-co-Lipschitz, if the cutoff self-force is `a₁`-Lipschitz and the `C⁰` gap is `≤ g₀ ≤ 1` (from 9b-1), then
inside the bootstrap `λ ≤ η` (`c η ≤ 1/2`) the mixed differences of the forward gap
`φ = ‖w - w'‖⁻¹ ((Ψ_{i,0,t} w - Φ_t w) - (Ψ_{i,0,t} w' - Φ_t w'))` (index species × pairs) satisfy a coupled
Gronwall inequality (`LemEstGronwall.coupled_gronwall`) with constants independent of `Ψ`; the smallness premise
`a T e^{K T} < η` closes the bootstrap (`LemEstClose.bootstrap_equi`). Output: the forward `C¹` gap is `≤ η`
and the uniform bound `Lip(Ψ_{i,t,0}) ≤ 2c` (the uniform `L` for TC-2 (H)).

Route: Workers/A/notes/LE9B_ROUTE.txt, UPDATE (15:25), 9b-2e PLAN (helper level, inside PRD-67).
Constants (PRD-67 P-2): `K`, `a` and the conclusion use only `a₁, g₀, AE1, AE2, Af1, Af2, R_f, c, ℓ, η, T_*`
and `W = ∑ |ω_j|`; the per-`Ψ` force Lipschitz constant enters only the bootstrap step size and the a-priori
bound of the Gronwall (never the conclusion).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstC1Core

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEstC1Gap

variable {d : ℕ}

/-- Lipschitz bound of a characteristic vector field `z ↦ (z.2, F z.1)`. -/
theorem charVec_lip {F : Pos d → Pos d} {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x x', ‖F x - F x'‖ ≤ L * ‖x - x'‖)
    (z z' : Phase d) : ‖((z.2, F z.1) : Phase d) - (z'.2, F z'.1)‖ ≤ (1 + L) * ‖z - z'‖ := by
  have h1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have h2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
  have h3 := hF z.1 z'.1
  have h0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have h4 : L * ‖z.1 - z'.1‖ ≤ L * ‖z - z'‖ := mul_le_mul_of_nonneg_left h1 hL
  rw [Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith

/-- `C^{1,1}` data of a characteristic vector field `z ↦ (z.2, E z.1)` from those of `E`. -/
theorem charVec_deriv {E : Pos d → Pos d} {DE : Pos d → Pos d →L[ℝ] Pos d}
    (hE : ∀ x, HasFDerivAt E (DE x) x) {A₁ A₂ : ℝ} (hA₂0 : 0 ≤ A₂) (hA₁ : ∀ x, ‖DE x‖ ≤ A₁)
    (hA₂ : ∀ x x', ‖DE x - DE x'‖ ≤ A₂ * ‖x - x'‖) :
    ∃ DV : Phase d → Phase d →L[ℝ] Phase d,
      (∀ z, HasFDerivAt (fun z : Phase d => ((z.2, E z.1) : Phase d)) (DV z) z) ∧
      (∀ z, ‖DV z‖ ≤ 1 + A₁) ∧ (∀ z z', ‖DV z - DV z'‖ ≤ A₂ * ‖z - z'‖) := by
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  refine ⟨fun z => (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
    ((DE z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))), fun z => ?_, fun z => ?_, fun z z' => ?_⟩
  · exact hasFDerivAt_snd.prodMk ((hE z.1).comp z hasFDerivAt_fst)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have h3 := (DE z.1).le_opNorm v.1
    have h4 : ‖DE z.1‖ * ‖v.1‖ ≤ A₁ * ‖v‖ :=
      mul_le_mul (hA₁ z.1) h1 (norm_nonneg _) hA₁0
    have h5 : ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((DE z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) v = (v.2, DE z.1 v.1) := rfl
    rw [h5, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg v]
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA₂0 (norm_nonneg _)) fun v => ?_
    have h5 : ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((DE z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) -
        (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((DE z'.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) v =
        ((0 : Pos d), (DE z.1 - DE z'.1) v.1) := by
      refine Prod.ext ?_ ?_
      · show v.2 - v.2 = 0
        exact sub_self _
      · show DE z.1 v.1 - DE z'.1 v.1 = (DE z.1 - DE z'.1) v.1
        rfl
    rw [h5, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hx : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
    refine ((DE z.1 - DE z'.1).le_opNorm v.1).trans ?_
    refine mul_le_mul ((hA₂ z.1 z'.1).trans (mul_le_mul_of_nonneg_left hx hA₂0)) h1 (norm_nonneg _)
      (mul_nonneg hA₂0 (norm_nonneg _))

/-- Rescaling a pointwise bound by the distance of the two initial points. -/
theorem inv_smul_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y Z : X} {e α β : ℝ}
    (he : 0 < e) (h : ‖Y‖ ≤ α * ‖Z‖ + β * e) : ‖e⁻¹ • Y‖ ≤ α * ‖e⁻¹ • Z‖ + β := by
  rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg he.le]
  have hi : 0 < e⁻¹ := inv_pos.2 he
  have := mul_le_mul_of_nonneg_left h hi.le
  have e1 : e⁻¹ * (α * ‖Z‖ + β * e) = α * (e⁻¹ * ‖Z‖) + β := by
    field_simp
  linarith

/-- **Field-gap Lipschitz constant `κ(λ)`** of the characteristic vector fields at one time, inside the
bootstrap (`c λ ≤ 1/2`), with the `C⁰` gap `≤ g₀ ≤ 1`. -/
theorem field_gap_kappa (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hf₀ : ∀ z, 0 ≤ f₀ z)
    {Q : Phase d → Phase d} {E : Pos d → Pos d} {ft : Phase d → ℝ} {Df : Phase d → Phase d →L[ℝ] ℝ}
    {Af1 Af2 Rf c a₁ g0 lam : ℝ} (hAf2 : 0 ≤ Af2) (hc0 : 0 ≤ c) (ha₁ : 0 ≤ a₁) (hg00 : 0 ≤ g0)
    (hlam0 : 0 ≤ lam) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hftm : Measurable ft) (hft0 : ∀ y, 0 ≤ ft y) (hftd : ∀ y, HasFDerivAt ft (Df y) y)
    (hf1 : ∀ y, ‖Df y‖ ≤ Af1) (hf2 : ∀ y y', ‖Df y - Df y'‖ ≤ Af2 * ‖y - y'‖)
    (hftR : ∀ y, ft y ≠ 0 → ‖y‖ ≤ Rf) (hY : ∀ w, ft (Q w) = f₀ w)
    (hE : ∀ x, E x = (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft))
    (hco : ∀ w w', ‖w - w'‖ ≤ c * ‖Q w - Q w'‖)
    (hS1 : ∀ i x x', ‖ζ x • selfForce s q hq N (side i) x - ζ x' • selfForce s q hq N (side i) x'‖ ≤
      a₁ * ‖x - x'‖)
    (hg0 : ∀ j z, ‖Q z - Ψ j 0 t z‖ ≤ g0) (hg01 : g0 ≤ 1)
    (hlam : ∀ j w w', ‖(Ψ j 0 t w - Q w) - (Ψ j 0 t w' - Q w')‖ ≤ lam * ‖w - w'‖)
    (hsmall : c * lam ≤ 1 / 2) (i : Fin n) (z z' : Phase d) :
    ‖(((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 +
          compField s f₀ (gridWeight N side) Ψ t z.1) : Phase d) - (z.2, E z.1)) -
      (((z'.2, ζ z'.1 • selfForce s q hq N (side i) z'.1 +
          compField s f₀ (gridWeight N side) Ψ t z'.1) : Phase d) - (z'.2, E z'.1))‖ ≤
      (a₁ + (∑ j, |gridWeight N side j|) * ((Af1 * (lam * (2 * c)) + Af2 * g0 * (1 + lam * (2 * c))) *
        fieldConst d s (Rf + 1 + 1) + 2 * (Af1 * g0) * fieldConst d s (Rf + 1))) * ‖z - z'‖ := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, ht.1.trans ht.2⟩
  have hAf10 : 0 ≤ Af1 := (norm_nonneg _).trans (hf1 0)
  have hP : ∀ j y, Ψ j 0 t (Ψ j t 0 y) = y := fun j y => by
    have := congrFun (hΨ.flow_comp j t ht 0 h0T t ht) y
    rw [hΨ.flow_id j t ht] at this
    exact this
  have hgj : ∀ j x, ‖Ψ j 0 t x - Q x‖ ≤ g0 := fun j x => by rw [norm_sub_rev]; exact hg0 j x
  have hdens := fun j y y' => dens_gap_lip (P := Ψ j 0 t) (Q := Q) (Pinv := Ψ j t 0) hftd hAf2 hf1 hf2
    (hP j) hlam0 hc0 hco (hlam j) (hgj j) hsmall y y'
  have hcd : ∀ j y, compDens f₀ Ψ j t y = ft (Q (Ψ j t 0 y)) := fun j y => (hY _).symm
  have hR : ∀ j y, compDens f₀ Ψ j t y - ft y ≠ 0 → ‖y‖ ≤ Rf + 1 := by
    intro j y hy
    by_cases hfy : ft y = 0
    · rw [hfy, sub_zero, hcd] at hy
      have h1 : ‖Q (Ψ j t 0 y)‖ ≤ Rf := hftR _ hy
      have h2 := hgj j (Ψ j t 0 y)
      rw [hP] at h2
      have h3 := norm_add_le (y - Q (Ψ j t 0 y)) (Q (Ψ j t 0 y))
      rw [sub_add_cancel] at h3
      linarith
    · exact (hftR y hfy).trans (by linarith)
  have hA : ∀ j y, |compDens f₀ Ψ j t y - ft y| ≤ Af1 * g0 := fun j y => by
    rw [hcd, ← Real.norm_eq_abs]; exact (hdens j y y).2.2
  have hℓ : ∀ j y y', |(compDens f₀ Ψ j t y - ft y) - (compDens f₀ Ψ j t y' - ft y')| ≤
      (Af1 * (lam * (2 * c)) + Af2 * g0 * (1 + lam * (2 * c))) * ‖y - y'‖ := fun j y y' => by
    rw [hcd, hcd, ← Real.norm_eq_abs]; exact (hdens j y y').2.1
  have hℓ0 : 0 ≤ Af1 * (lam * (2 * c)) + Af2 * g0 * (1 + lam * (2 * c)) := by positivity
  have hF := LemEstFieldLip.compField_gap_lip hd hs0 hsd hΨ hf₀ (gridWeight N side) hftm hft0 hℓ0 ht hA hR
    hℓ z.1 z'.1
  rw [← hE, ← hE] at hF
  have hx : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have e1 : (((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 +
          compField s f₀ (gridWeight N side) Ψ t z.1) : Phase d) - (z.2, E z.1)) -
      (((z'.2, ζ z'.1 • selfForce s q hq N (side i) z'.1 +
          compField s f₀ (gridWeight N side) Ψ t z'.1) : Phase d) - (z'.2, E z'.1)) =
      ((0 : Pos d), (ζ z.1 • selfForce s q hq N (side i) z.1 - ζ z'.1 • selfForce s q hq N (side i) z'.1) +
        ((compField s f₀ (gridWeight N side) Ψ t z.1 - E z.1) -
          (compField s f₀ (gridWeight N side) Ψ t z'.1 - E z'.1))) := by
    refine Prod.ext ?_ ?_
    · show (z.2 - z.2) - (z'.2 - z'.2) = 0
      simp only [sub_self]
    · show ((ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ t z.1) -
          E z.1) - ((ζ z'.1 • selfForce s q hq N (side i) z'.1 +
          compField s f₀ (gridWeight N side) Ψ t z'.1) - E z'.1) = _
      abel_nf
  rw [e1, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine (norm_add_le _ _).trans ?_
  have hS := hS1 i z.1 z'.1
  set W : ℝ := ∑ j, |gridWeight N side j| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg _
  set X : ℝ := (Af1 * (lam * (2 * c)) + Af2 * g0 * (1 + lam * (2 * c))) * fieldConst d s (Rf + 1 + 1) +
    2 * (Af1 * g0) * fieldConst d s (Rf + 1) with hX
  have hX0 : 0 ≤ X := by
    have := fieldConst_nonneg hsd (Rf + 1 + 1)
    have := fieldConst_nonneg hsd (Rf + 1)
    positivity
  have h1 : a₁ * ‖z.1 - z'.1‖ ≤ a₁ * ‖z - z'‖ := mul_le_mul_of_nonneg_left hx ha₁
  have h2 : W * (X * ‖z.1 - z'.1‖) ≤ W * (X * ‖z - z'‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hX0) hW0
  have e2 : (a₁ + W * X) * ‖z - z'‖ = a₁ * ‖z - z'‖ + W * (X * ‖z - z'‖) := by ring
  rw [e2]
  linarith

/-- Arithmetic: `κ(λ) ≤ b + k₁ λ` (uses `g₀ ≤ 1`). -/
theorem kappa_le {a₁ W F1 F2 Af1 Af2 g0 lam c : ℝ} (hW : 0 ≤ W) (hF2 : 0 ≤ F2) (hAf2 : 0 ≤ Af2)
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hg01 : g0 ≤ 1) :
    a₁ + W * ((Af1 * (lam * (2 * c)) + Af2 * g0 * (1 + lam * (2 * c))) * F2 + 2 * (Af1 * g0) * F1) ≤
      a₁ + W * (Af2 * g0 * F2 + 2 * (Af1 * g0) * F1) + W * F2 * (2 * c) * (Af1 + Af2) * lam := by
  have h0 : 0 ≤ 1 - g0 := by linarith
  have h1 : 0 ≤ W * F2 * (2 * c) * lam * Af2 * (1 - g0) := by positivity
  linarith

/-- Arithmetic: the coupled-Gronwall constants `K`, `a` inside the bootstrap. -/
theorem K_arith {b k₁ η AE1 AE2 g0 ℓ lam G m : ℝ} (hb1 : b ≤ 1) (hk₁ : 0 ≤ k₁)
    (hAE1 : 0 ≤ AE1) (hAE2 : 0 ≤ AE2) (hg01 : g0 ≤ 1) (hℓ : 0 ≤ ℓ) (hlam0 : 0 ≤ lam)
    (hlamη : lam ≤ η) (hlamG : lam ≤ G) (hm0 : 0 ≤ m) (hmG : m ≤ G) :
    (b + k₁ * lam + (1 + AE1) + AE2 * g0) * m + (b + k₁ * lam + AE2 * g0) * ℓ ≤
      (1 + k₁ * η + (1 + AE1) + AE2 + k₁ * ℓ) * G + (b + AE2 * g0) * ℓ := by
  have h5 : k₁ * lam ≤ k₁ * η := mul_le_mul_of_nonneg_left hlamη hk₁
  have h6 : AE2 * g0 ≤ AE2 := by nlinarith
  have hG0 : 0 ≤ G := hm0.trans hmG
  have h1 : (b + k₁ * lam + (1 + AE1) + AE2 * g0) * m ≤ (1 + k₁ * η + (1 + AE1) + AE2) * G :=
    mul_le_mul (by linarith) hmG hm0 (by nlinarith)
  have h2 : k₁ * lam * ℓ ≤ k₁ * G * ℓ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamG hk₁) hℓ
  nlinarith [h1, h2]

/-- Generic: a pointwise Lipschitz bound from bounds of the rescaled differences over distinct pairs. -/
theorem lip_of_pairs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : X → X → X}
    (hD : ∀ w, D w w = 0) {lam : ℝ} (h : ∀ w w', w ≠ w' → ‖‖w - w'‖⁻¹ • D w w'‖ ≤ lam) (w w' : X) :
    ‖D w w'‖ ≤ lam * ‖w - w'‖ := by
  by_cases hww : w = w'
  · subst hww
    rw [hD, norm_zero, sub_self, norm_zero, mul_zero]
  · have he : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hww)
    have h1 := h w w' hww
    rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ he] at h1
    linarith

/-- Generic: bound of a rescaled mixed difference of two Lipschitz maps. -/
theorem pair_pos_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q p' q' : X}
    {e LP ℓ : ℝ} (he : 0 < e) (hp : ‖p - p'‖ ≤ LP * e) (hq : ‖q - q'‖ ≤ ℓ * e) :
    ‖e⁻¹ • ((p - q) - (p' - q'))‖ ≤ LP + ℓ := by
  have e1 : (p - q) - (p' - q') = (p - p') - (q - q') := by abel
  rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he]
  have h := (norm_sub_le (p - p') (q - q')).trans (add_le_add hp hq)
  linarith

/-- Generic: bound of a rescaled mixed difference of two vector fields along Lipschitz maps. -/
theorem pair_vel_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V U : X → X}
    {p q p' q' : X} {e LV LU LP ℓ : ℝ} (he : 0 < e) (hLV : 0 ≤ LV) (hLU : 0 ≤ LU)
    (hV : ‖V p - V p'‖ ≤ LV * ‖p - p'‖) (hU : ‖U q - U q'‖ ≤ LU * ‖q - q'‖)
    (hp : ‖p - p'‖ ≤ LP * e) (hq : ‖q - q'‖ ≤ ℓ * e) :
    ‖e⁻¹ • ((V p - U q) - (V p' - U q'))‖ ≤ LV * LP + LU * ℓ := by
  have e1 : (V p - U q) - (V p' - U q') = (V p - V p') - (U q - U q') := by abel
  rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he]
  have h1 := hV.trans (mul_le_mul_of_nonneg_left hp hLV)
  have h2 := hU.trans (mul_le_mul_of_nonneg_left hq hLU)
  have h3 := norm_sub_le (V p - V p') (U q - U q')
  have e2 : e * (LV * LP + LU * ℓ) = LV * (LP * e) + LU * (ℓ * e) := by ring
  rw [e2]
  linarith

/-- **Abstract bootstrap with coupled Gronwall.** A family `φ p` of curves starting at `0`, equi-Lipschitz in
time, whose derivatives satisfy `‖φ' p u‖ ≤ K G + a` whenever all `‖φ j u‖ ≤ G` and `≤ η`, stays `≤ η` on
`[0, T]` if `a T e^{K T} < η`. -/
theorem boot_abstract {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T η K a D0 Lt : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hK0 : 0 ≤ K) (ha0 : 0 ≤ a) (hLt0 : 0 ≤ Lt) {φ φ' : ι → ℝ → X}
    (hφ0 : ∀ p, φ p 0 = 0)
    (hφ : ∀ p, ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (φ p) (φ' p u) (Icc 0 T) u)
    (hD0 : ∀ p, ∀ u ∈ Icc (0 : ℝ) T, ‖φ p u‖ ≤ D0) (hLt : ∀ p, ∀ u ∈ Icc (0 : ℝ) T, ‖φ' p u‖ ≤ Lt)
    (hcl : ∀ u ∈ Icc (0 : ℝ) T, ∀ G : ℝ, 0 ≤ G → (∀ j, ‖φ j u‖ ≤ G) → (∀ j, ‖φ j u‖ ≤ η) →
      ∀ p, ‖φ' p u‖ ≤ K * G + a)
    (hsmall : a * T * Real.exp (K * T) < η) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) T, ‖φ p t‖ ≤ η := by
  set c' : ℝ := a * T * Real.exp (K * T) / η with hc'
  have hc'1 : c' < 1 := by rw [hc', div_lt_one hη]; exact hsmall
  have hgapLip : ∀ p, ∀ u ∈ Icc (0 : ℝ) T, ∀ u' ∈ Icc (0 : ℝ) T,
      |‖φ p u‖ / η - ‖φ p u'‖ / η| ≤ Lt / η * |u - u'| := by
    intro p u hu u' hu'
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (hφ p) (hLt p) hu' hu
    rw [Real.norm_eq_abs] at h
    rw [← sub_div, abs_div, abs_of_pos hη, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans h) hη.le
  have himp : ∀ t ∈ Icc (0 : ℝ) T, (∀ p, ∀ u ∈ Icc (0 : ℝ) t, ‖φ p u‖ / η ≤ 1) →
      ∀ p, ∀ u ∈ Icc (0 : ℝ) t, ‖φ p u‖ / η ≤ c' := by
    intro t ht hyp
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hyη : ∀ p, ∀ u ∈ Icc (0 : ℝ) t, ‖φ p u‖ ≤ η := fun p u hu => (div_le_one hη).1 (hyp p u hu)
    have hG := LemEstGronwall.coupled_gronwall (T := t) hK0 ha0 (φ := φ) (φ' := φ') hφ0
      (fun p u hu => (hφ p u (hsub hu)).mono hsub) (fun p u hu => hD0 p u (hsub hu))
      (fun g hg hgφ p u hu => hcl u (hsub hu) (g u) (hg u hu) (fun j => hgφ j u hu)
        (fun j => hyη j u hu) p)
    intro p u hu
    have h1 := hG p u hu
    have hut : u ≤ T := hu.2.trans ht.2
    have h2 : a * u * Real.exp (K * u) ≤ a * T * Real.exp (K * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hut ha0)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hut hK0)) (Real.exp_pos _).le (mul_nonneg ha0 hT)
    rw [hc']
    exact div_le_div_of_nonneg_right (h1.trans h2) hη.le
  have hboot := LemEstClose.bootstrap_equi (gap := fun p u => ‖φ p u‖ / η) hc'1 (div_nonneg hLt0 hη.le)
    hgapLip (fun p => by
      show ‖φ p 0‖ / η ≤ 1
      rw [hφ0, norm_zero, zero_div]
      exact zero_le_one) himp
  intro p t ht
  exact (div_le_one hη).1 ((hboot p t ht).trans hc'1.le)

/-- **Mixed-difference derivative at one time**, inside the bootstrap (`c λ ≤ 1/2`): the rescaled mixed
difference of the characteristic vector fields along `Ψ_{i,0,t}` and `Q = Φ_t` is bounded by
`(b + k₁ λ + (1 + AE1) + AE2 g₀) ‖φ‖ + (b + k₁ λ + AE2 g₀) ℓ`. -/
theorem pair_deriv_bound (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hf₀ : ∀ z, 0 ≤ f₀ z)
    {Q : Phase d → Phase d} {E : Pos d → Pos d} {DE : Pos d → Pos d →L[ℝ] Pos d}
    {ft : Phase d → ℝ} {Df : Phase d → Phase d →L[ℝ] ℝ}
    {AE1 AE2 Af1 Af2 Rf c ℓ a₁ g0 lam : ℝ} (hAE2 : 0 ≤ AE2) (hAf2 : 0 ≤ Af2) (hc0 : 0 ≤ c)
    (hℓ0 : 0 ≤ ℓ) (ha₁ : 0 ≤ a₁) (hg00 : 0 ≤ g0) (hlam0 : 0 ≤ lam) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hEd : ∀ x, HasFDerivAt E (DE x) x) (hE1 : ∀ x, ‖DE x‖ ≤ AE1)
    (hE2 : ∀ x x', ‖DE x - DE x'‖ ≤ AE2 * ‖x - x'‖)
    (hftm : Measurable ft) (hft0 : ∀ y, 0 ≤ ft y) (hftd : ∀ y, HasFDerivAt ft (Df y) y)
    (hf1 : ∀ y, ‖Df y‖ ≤ Af1) (hf2 : ∀ y y', ‖Df y - Df y'‖ ≤ Af2 * ‖y - y'‖)
    (hftR : ∀ y, ft y ≠ 0 → ‖y‖ ≤ Rf) (hY : ∀ w, ft (Q w) = f₀ w)
    (hE : ∀ x, E x = (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas ft))
    (hℓ : ∀ w w', ‖Q w - Q w'‖ ≤ ℓ * ‖w - w'‖) (hco : ∀ w w', ‖w - w'‖ ≤ c * ‖Q w - Q w'‖)
    (hS1 : ∀ i x x', ‖ζ x • selfForce s q hq N (side i) x - ζ x' • selfForce s q hq N (side i) x'‖ ≤
      a₁ * ‖x - x'‖)
    (hg0 : ∀ j z, ‖Q z - Ψ j 0 t z‖ ≤ g0) (hg01 : g0 ≤ 1)
    (hlam : ∀ j w w', ‖(Ψ j 0 t w - Q w) - (Ψ j 0 t w' - Q w')‖ ≤ lam * ‖w - w'‖)
    (hsmall : c * lam ≤ 1 / 2) (i : Fin n) {w w' : Phase d} (hww : w ≠ w') :
    ‖‖w - w'‖⁻¹ • ((((((Ψ i 0 t w).2, ζ (Ψ i 0 t w).1 • selfForce s q hq N (side i) (Ψ i 0 t w).1 +
          compField s f₀ (gridWeight N side) Ψ t (Ψ i 0 t w).1) : Phase d) - ((Q w).2, E (Q w).1)) -
        ((((Ψ i 0 t w').2, ζ (Ψ i 0 t w').1 • selfForce s q hq N (side i) (Ψ i 0 t w').1 +
          compField s f₀ (gridWeight N side) Ψ t (Ψ i 0 t w').1) : Phase d) - ((Q w').2, E (Q w').1))))‖ ≤
      (a₁ + (∑ j, |gridWeight N side j|) * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) +
          2 * (Af1 * g0) * fieldConst d s (Rf + 1)) +
        (∑ j, |gridWeight N side j|) * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) * lam +
          (1 + AE1) + AE2 * g0) * ‖‖w - w'‖⁻¹ • ((Ψ i 0 t w - Q w) - (Ψ i 0 t w' - Q w'))‖ +
      (a₁ + (∑ j, |gridWeight N side j|) * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) +
          2 * (Af1 * g0) * fieldConst d s (Rf + 1)) +
        (∑ j, |gridWeight N side j|) * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) * lam +
          AE2 * g0) * ℓ := by
  have he : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hww)
  obtain ⟨DV, hDV, hDV1, hDV2⟩ := charVec_deriv hEd hAE2 hE1 hE2
  have hκ := field_gap_kappa hd hs0 hsd hΨ hf₀ hAf2 hc0 ha₁ hg00 hlam0 ht hftm hft0 hftd hf1 hf2 hftR hY
    hE hco hS1 hg0 hg01 hlam hsmall i
  have hW0 : 0 ≤ ∑ j, |gridWeight N side j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hAf10 : 0 ≤ Af1 := (norm_nonneg _).trans (hf1 0)
  have hκ0 : 0 ≤ a₁ + (∑ j, |gridWeight N side j|) * ((Af1 * (lam * (2 * c)) +
      Af2 * g0 * (1 + lam * (2 * c))) * fieldConst d s (Rf + 1 + 1) +
      2 * (Af1 * g0) * fieldConst d s (Rf + 1)) := by
    have := fieldConst_nonneg hsd (Rf + 1 + 1)
    have := fieldConst_nonneg hsd (Rf + 1)
    positivity
  have hκb := kappa_le (a₁ := a₁) (F1 := fieldConst d s (Rf + 1)) hW0 (fieldConst_nonneg hsd (Rf + 1 + 1))
    hAf2 hc0 hlam0 hg01 (Af1 := Af1)
  have hm := mixed_deriv_le (Vf := fun z : Phase d => ((z.2, E z.1) : Phase d))
    (VΨ := fun z : Phase d => ((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 +
      compField s f₀ (gridWeight N side) Ψ t z.1) : Phase d)) (DVf := DV) hDV hAE2 hκ0 hDV1 hDV2
    (fun z z' => hκ z z') (p := Ψ i 0 t w) (q := Q w) (p' := Ψ i 0 t w') (q' := Q w') (g := g0)
    (ℓ := ℓ) (e := ‖w - w'‖) (by rw [norm_sub_rev]; exact hg0 i w') (hℓ w w')
  have hs := inv_smul_bound he hm
  refine hs.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) hℓ0

/-- Per-`Ψ` Lipschitz constants of the comparison vector fields and of the forward comparison maps (used
only for the bootstrap step size and the a-priori bound; never in a conclusion of this file). -/
theorem perPsi_lip (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hT : 0 ≤ Tst) :
    ∃ LV LP : ℝ, 0 ≤ LV ∧ 0 ≤ LP ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ z z' : Phase d,
        ‖((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ u z.1) : Phase d) - ((z'.2, ζ z'.1 • selfForce s q hq N (side i) z'.1 + compField s f₀ (gridWeight N side) Ψ u z'.1) : Phase d)‖ ≤ LV * ‖z - z'‖) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w w', ‖Ψ i 0 u w - Ψ i 0 u w'‖ ≤ LP * ‖w - w'‖) := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  obtain ⟨LF, BF, hF⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  have hLF : 0 ≤ 1 + (LF : ℝ) := by positivity
  have hVL : ∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ z z' : Phase d,
      ‖((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ u z.1) : Phase d) - ((z'.2, ζ z'.1 • selfForce s q hq N (side i) z'.1 + compField s f₀ (gridWeight N side) Ψ u z'.1) : Phase d)‖ ≤ (1 + (LF : ℝ)) * ‖z - z'‖ :=
    fun i u hu z z' => charVec_lip
      (F := fun x => ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x)
      LF.2 (fun x x' => by
        have h := (hF i u hu).1.dist_le_mul x x'
        rwa [dist_eq_norm, dist_eq_norm] at h) z z'
  refine ⟨1 + (LF : ℝ), Real.exp ((1 + (LF : ℝ)) * Tst), hLF, (Real.exp_pos _).le, hVL, ?_⟩
  intro i u hu w w'
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 Tst := Icc_subset_Icc_right hu.2
  have hVlip : ∀ r ∈ Icc (0 : ℝ) u, LipschitzWith (1 + LF) (fun z : Phase d => ((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ r z.1) : Phase d)) := fun r hr =>
    LipschitzWith.of_dist_le_mul fun z z' => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_one]
      exact hVL i r (hsub hr) z z'
  have hder : ∀ z, ∀ r ∈ Icc (0 : ℝ) u, HasDerivWithinAt (fun r => Ψ i 0 r z)
      ((fun r (z : Phase d) => ((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ r z.1) : Phase d)) r (Ψ i 0 r z)) (Icc 0 u) r :=
    fun z r hr => (hΨ.flow_ode i z 0 h0T r (hsub hr)).mono hsub
  have h := LaneE.C4.traj_lip (V := fun r (z : Phase d) => ((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ r z.1) : Phase d)) hVlip (hder w) (hder w') hu.1
  have hΨ0 : ∀ z, Ψ i 0 0 z = z := fun z => congrFun (hΨ.flow_id i 0 h0T) z
  rw [hΨ0, hΨ0, NNReal.coe_add, NNReal.coe_one] at h
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hLF)) (norm_nonneg _)

/-- **LE-9b (2e), core.** Uniform `C¹` closeness of the comparison flows to the reference flow (forward gap
Lipschitz quotient `≤ η`) and the uniform bound `Lip(Ψ_{i,t,0}) ≤ 2c` of the backward comparison maps
(the uniform `L` for TC-2 (H)), inside the bootstrap closed by `a T_* e^{K T_*} < η`. -/
theorem compFlow_C1_close (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hf₀ : ∀ z, 0 ≤ f₀ z)
    {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {DE : ℝ → Pos d → Pos d →L[ℝ] Pos d}
    {ft : ℝ → Phase d → ℝ} {Df : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    {AE1 AE2 Af1 Af2 Rf c ℓ a₁ g0 η : ℝ} (hT : 0 ≤ Tst) (hAE2 : 0 ≤ AE2) (hAf2 : 0 ≤ Af2)
    (hc0 : 0 ≤ c) (hℓ0 : 0 ≤ ℓ) (ha₁ : 0 ≤ a₁) (hg00 : 0 ≤ g0) (hη : 0 < η)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 Tst) t)
    (hEd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, HasFDerivAt (E t) (DE t x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖DE t x‖ ≤ AE1)
    (hE2 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x', ‖DE t x - DE t x'‖ ≤ AE2 * ‖x - x'‖)
    (hE : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      E t x = (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)))
    (hftm : ∀ t ∈ Icc (0 : ℝ) Tst, Measurable (ft t))
    (hft0 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, 0 ≤ ft t y)
    (hftd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, HasFDerivAt (ft t) (Df t y) y)
    (hf1 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ‖Df t y‖ ≤ Af1)
    (hf2 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y y', ‖Df t y - Df t y'‖ ≤ Af2 * ‖y - y'‖)
    (hftR : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hY : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w, ft t (Φ t w) = f₀ w)
    (hℓ : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w', ‖Φ t w - Φ t w'‖ ≤ ℓ * ‖w - w'‖)
    (hco : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w', ‖w - w'‖ ≤ c * ‖Φ t w - Φ t w'‖)
    (hS1 : ∀ i x x', ‖ζ x • selfForce s q hq N (side i) x - ζ x' • selfForce s q hq N (side i) x'‖ ≤
      a₁ * ‖x - x'‖)
    (hg0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ g0) (hg01 : g0 ≤ 1)
    (hb1 : a₁ + (∑ j, |gridWeight N side j|) * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) +
      2 * (Af1 * g0) * fieldConst d s (Rf + 1)) ≤ 1)
    (hcη : c * η ≤ 1 / 2)
    (hsmall : (a₁ + (∑ j, |gridWeight N side j|) * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) +
        2 * (Af1 * g0) * fieldConst d s (Rf + 1)) + AE2 * g0) * ℓ * Tst *
      Real.exp ((1 + (∑ j, |gridWeight N side j|) * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) * η +
        (1 + AE1) + AE2 + (∑ j, |gridWeight N side j|) * fieldConst d s (Rf + 1 + 1) * (2 * c) *
          (Af1 + Af2) * ℓ) * Tst) < η) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
      ‖(Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w')‖ ≤ η * ‖w - w'‖ ∧
      ‖Ψ i t 0 w - Ψ i t 0 w'‖ ≤ 2 * c * ‖w - w'‖ := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hW0 : 0 ≤ ∑ j, |gridWeight N side j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hfc1 := fieldConst_nonneg hsd (Rf + 1)
  have hfc2 := fieldConst_nonneg hsd (Rf + 1 + 1)
  have hAf10 : 0 ≤ Af1 := (norm_nonneg _).trans (hf1 0 h0T 0)
  have hAE10 : 0 ≤ AE1 := (norm_nonneg _).trans (hE1 0 h0T 0)
  have hk₁0 : 0 ≤ (∑ j, |gridWeight N side j|) * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) := by
    positivity
  obtain ⟨LV, LP, hLV0, hLP0, hVL, hPL⟩ := perPsi_lip hd hs0 hsd hζ hΨ hT
  have hΨ0 : ∀ i z, Ψ i 0 0 z = z := fun i z => congrFun (hΨ.flow_id i 0 h0T) z
  have hELip : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x x', ‖E u x - E u x'‖ ≤ AE1 * ‖x - x'‖ := fun u hu x x' =>
    lip_of_deriv_bound (hEd u hu) (hE1 u hu) x x'
  have key : ∀ p : Fin n × {pr : Phase d × Phase d // pr.1 ≠ pr.2}, ∀ t ∈ Icc (0 : ℝ) Tst,
      ‖‖p.2.1.1 - p.2.1.2‖⁻¹ • ((Ψ p.1 0 t p.2.1.1 - Φ t p.2.1.1) - (Ψ p.1 0 t p.2.1.2 - Φ t p.2.1.2))‖ ≤
        η := by
    refine boot_abstract (D0 := LP + ℓ) (Lt := LV * LP + (1 + AE1) * ℓ)
      (φ' := fun p u => ‖p.2.1.1 - p.2.1.2‖⁻¹ • (((((Ψ p.1 0 u p.2.1.1).2, ζ (Ψ p.1 0 u p.2.1.1).1 • selfForce s q hq N (side p.1) (Ψ p.1 0 u p.2.1.1).1 + compField s f₀ (gridWeight N side) Ψ u (Ψ p.1 0 u p.2.1.1).1) : Phase d) - ((Φ u p.2.1.1).2, E u (Φ u p.2.1.1).1)) -
        ((((Ψ p.1 0 u p.2.1.2).2, ζ (Ψ p.1 0 u p.2.1.2).1 • selfForce s q hq N (side p.1) (Ψ p.1 0 u p.2.1.2).1 + compField s f₀ (gridWeight N side) Ψ u (Ψ p.1 0 u p.2.1.2).1) : Phase d) - ((Φ u p.2.1.2).2, E u (Φ u p.2.1.2).1))))
      hT hη (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ hsmall
    · intro p
      simp only [hΨ0, hΦ0, sub_self, smul_zero]
    · intro p u hu
      exact (((hΨ.flow_ode p.1 p.2.1.1 0 h0T u hu).sub (hΦ p.2.1.1 u hu)).sub
        ((hΨ.flow_ode p.1 p.2.1.2 0 h0T u hu).sub (hΦ p.2.1.2 u hu))).const_smul (‖p.2.1.1 - p.2.1.2‖⁻¹)
    · rintro ⟨i, ⟨⟨w, w'⟩, hww⟩⟩ u hu
      have hww' : w ≠ w' := hww
      exact pair_pos_bound (norm_pos_iff.2 (sub_ne_zero.2 hww')) (hPL i u hu w w') (hℓ u hu w w')
    · rintro ⟨i, ⟨⟨w, w'⟩, hww⟩⟩ u hu
      have hww' : w ≠ w' := hww
      exact pair_vel_bound (V := fun z : Phase d => ((z.2, ζ z.1 • selfForce s q hq N (side i) z.1 + compField s f₀ (gridWeight N side) Ψ u z.1) : Phase d)) (U := fun z : Phase d => ((z.2, E u z.1) : Phase d))
        (norm_pos_iff.2 (sub_ne_zero.2 hww')) hLV0 (by linarith) (hVL i u hu _ _)
        (charVec_lip (F := E u) hAE10 (hELip u hu) _ _) (hPL i u hu w w') (hℓ u hu w w')
    · intro u hu G hG hφG hφη
      rintro ⟨i, ⟨⟨w, w'⟩, hww⟩⟩
      have hww' : w ≠ w' := hww
      have hlam0 : 0 ≤ min G η := le_min hG hη.le
      have hfwd : ∀ j w w', ‖(Ψ j 0 u w - Φ u w) - (Ψ j 0 u w' - Φ u w')‖ ≤ min G η * ‖w - w'‖ :=
        fun j => lip_of_pairs (D := fun w w' => (Ψ j 0 u w - Φ u w) - (Ψ j 0 u w' - Φ u w'))
          (fun w => by simp only [sub_self]) (fun w w' h => le_min (hφG (j, ⟨(w, w'), h⟩))
            (hφη (j, ⟨(w, w'), h⟩)))
      have hclam : c * min G η ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hc0).trans hcη
      have h := pair_deriv_bound hd hs0 hsd hΨ hf₀ hAE2 hAf2 hc0 hℓ0 ha₁ hg00 hlam0 hu (hEd u hu) (hE1 u hu)
        (hE2 u hu) (hftm u hu) (hft0 u hu) (hftd u hu) (hf1 u hu) (hf2 u hu) (hftR u hu) (hY u hu) (hE u hu)
        (hℓ u hu) (hco u hu) hS1 (fun j z => hg0 j u hu z) hg01 hfwd hclam i hww'
      exact h.trans (K_arith hb1 hk₁0 hAE10 hAE2 hg01 hℓ0 hlam0 (min_le_right _ _) (min_le_left _ _)
        (norm_nonneg _) (hφG (i, ⟨(w, w'), hww⟩)))
  have hfin : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
      ‖(Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w')‖ ≤ η * ‖w - w'‖ := fun i t ht =>
    lip_of_pairs (D := fun w w' => (Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w'))
      (fun w => by simp only [sub_self]) (fun w w' h => key (i, ⟨(w, w'), h⟩) t ht)
  intro i t ht w w'
  refine ⟨hfin i t ht w w', ?_⟩
  have hP : ∀ y, Ψ i 0 t (Ψ i t 0 y) = y := fun y => by
    have := congrFun (hΨ.flow_comp i t ht 0 h0T t ht) y
    rw [hΨ.flow_id i t ht] at this
    exact this
  exact (dens_gap_lip (P := Ψ i 0 t) (Q := Φ t) (Pinv := Ψ i t 0) (hftd t ht) hAf2 (hf1 t ht) (hf2 t ht)
    hP hη.le hc0 (hco t ht) (hfin i t ht) (fun x => by rw [norm_sub_rev]; exact hg0 i t ht x) hcη w w').1

end KineticRiesz.Impl.LaneA.LemEstC1Core
