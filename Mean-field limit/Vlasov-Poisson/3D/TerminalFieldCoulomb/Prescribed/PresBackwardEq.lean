import Mathlib
import TerminalFieldCoulomb.Prescribed.PresBackwardCont
import TerminalFieldCoulomb.Prescribed.PresMarkov
import TerminalFieldCoulomb.Prescribed.PresGenerator

/-!
# `pres_backward_equation` (the corresponding source passage): the classical backward equation at fixed `a, j`

For a field `E` that is bounded (`‖E‖ ≤ M`), `C²` in space with `‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂` (the
mollified field `E_j` at fixed `j`, `spaceMollify_isC2`), a test `φ ∈ C²` with bounded
derivatives up to order two (at fixed `a`, `φ = e^{dh}` or `φ = h`), `ν ≥ 0` and a horizon
`t ≤ T`, the transition function `u(s, z) = P_{s,t} φ (z)` satisfies (`pres_backward_equation`):

* `u` is jointly continuous; `u(s, ·)` is `C²` with derivatives `Du`, `D²u` jointly continuous
  in `(s, z)` on `[t - T, t] × ℝ⁶` and bounded by constants `C₁`, `C₂` depending only on
  `B, B₂, T, A₁, A₂` (uniform in the Brownian motion and in `ν`);
* for `0 < s < t`, `u(·, z)` is differentiable with the **backward Kolmogorov equation**

    `∂ₛ u + v · ∇_y u + E(s, y) · ∇_v u + ν Δ_v u = 0`,

  in the form `∂ₛ u(s, z) = -(Du(s, z)(v, E(s, y)) + ν Σᵢ D²u(s, z)((0, eᵢ), (0, eᵢ)))`.

Route (the source's "Itô's formula and the Markov property"): the Markov property
(`pres_markov`) writes every difference quotient in time as
`(E u(b, Ψ_{a,b}(z)) - u(b, z)) / (b - a)` with `{a, b} = {s, s + h}`; the generator estimate
(`gen_estimate`: second-order Taylor expansion, `E ΔW = 0`, `E ΔW ΔWᵀ = (b - a) I`) and the joint
continuity of `Du`, `D²u` (`pres_backward_cont`) give the limit.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

universe u

/-- Splitting of the generator bound into a part independent of `k` and a part `O(k)`. -/
theorem genBound_le {M K ν vn C₁ C₂ θ δ ε₂ εE k : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (hvn : 0 ≤ vn) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hθ : 0 < θ) (hε₂ : ε₂ ≤ 1)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    genBound M K ν vn C₁ C₂ θ δ ε₂ εE k ≤
      (C₁ * εE + C₁ * (1 + K) * θ + 3 * C₂ * ν * θ + 12 * ν * ε₂) +
        k * (C₁ * (M + K * (vn + M)) + C₁ * (1 + K) * (108 * ν ^ 2 / θ ^ 3) +
          C₂ / 2 * (1 / θ + 1) * genβ M K ν vn + 2 * genβ M K ν vn +
          2 * C₂ * (864 * ν ^ 2 + 8 * genγ M K ν vn) / δ ^ 2) := by
  have hβ : 0 ≤ genβ M K ν vn := by unfold genβ; positivity
  have h1 : C₁ * (1 + K) * (108 * ν ^ 2 * k ^ 2 / θ ^ 3) ≤
      k * (C₁ * (1 + K) * (108 * ν ^ 2 / θ ^ 3)) := by
    have : k ^ 2 ≤ k := by nlinarith
    have h0 : 0 ≤ C₁ * (1 + K) * (108 * ν ^ 2 / θ ^ 3) := by positivity
    calc C₁ * (1 + K) * (108 * ν ^ 2 * k ^ 2 / θ ^ 3)
        = k ^ 2 * (C₁ * (1 + K) * (108 * ν ^ 2 / θ ^ 3)) := by ring
      _ ≤ k * (C₁ * (1 + K) * (108 * ν ^ 2 / θ ^ 3)) := by gcongr
  have h2 : ε₂ * (2 * k * genβ M K ν vn) ≤ 2 * k * genβ M K ν vn := by
    have : 0 ≤ 2 * k * genβ M K ν vn := by positivity
    rcases le_total 0 ε₂ with h | h
    · nlinarith
    · nlinarith
  unfold genBound
  have e : C₁ * (k * (M + K * (vn + M)) + εE + (1 + K) * (θ + 108 * ν ^ 2 * k ^ 2 / θ ^ 3)) =
      C₁ * εE + C₁ * (1 + K) * θ + k * (C₁ * (M + K * (vn + M))) +
        C₁ * (1 + K) * (108 * ν ^ 2 * k ^ 2 / θ ^ 3) := by ring
  have e2 : ε₂ * (12 * ν + 2 * k * genβ M K ν vn) = 12 * ν * ε₂ + ε₂ * (2 * k * genβ M K ν vn) := by
    ring
  have e3 : C₂ / 2 * (6 * ν * θ + (1 / θ + 1) * k * genβ M K ν vn) =
      3 * C₂ * ν * θ + k * (C₂ / 2 * (1 / θ + 1) * genβ M K ν vn) := by ring
  have e4 : 2 * C₂ * k * (864 * ν ^ 2 + 8 * genγ M K ν vn) / δ ^ 2 =
      k * (2 * C₂ * (864 * ν ^ 2 + 8 * genγ M K ν vn) / δ ^ 2) := by ring
  rw [e, e2, e3, e4]
  nlinarith

section GenericModuli

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Moduli of continuity of the phase derivatives at `(s, z)` (generic phase space). -/
theorem exists_moduli (Du : ℝ → X → X →L[ℝ] ℝ) (D2u : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ) {s : ℝ} {z : X}
    (hDuc : ContinuousAt (uncurry Du) (s, z)) (hD2uc : ContinuousAt (uncurry D2u) (s, z))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ η > 0, ∀ b, |b - s| < η → dist (Du b z) (Du s z) ≤ lam ∧
      dist (D2u b z) (D2u s z) ≤ lam / 2 ∧
      ∀ x, dist x z ≤ η / 2 → dist (D2u b x) (D2u b z) ≤ lam := by
  obtain ⟨η₁, hη₁, h₁⟩ := (@Metric.continuousAt_iff (ℝ × X) (X →L[ℝ] ℝ) _ _ (uncurry Du)
    (s, z)).1 hDuc lam hlam
  obtain ⟨η₂, hη₂, h₂⟩ := (@Metric.continuousAt_iff (ℝ × X) (X →L[ℝ] X →L[ℝ] ℝ) _ _
    (uncurry D2u) (s, z)).1 hD2uc (lam / 2) (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun b hb => ?_⟩
  have hb1 : |b - s| < η₁ := hb.trans_le (min_le_left _ _)
  have hb2 : |b - s| < η₂ := hb.trans_le (min_le_right _ _)
  have d2 : dist (b, z) (s, z) < η₂ := by
    rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]; exact ⟨hb2, hη₂⟩
  have e2' := h₂ d2
  have e2 : dist (D2u b z) (D2u s z) < lam / 2 := e2'
  refine ⟨?_, le_of_lt e2, fun x hx => ?_⟩
  · have d1 : dist (b, z) (s, z) < η₁ := by
      rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]; exact ⟨hb1, hη₁⟩
    have e1' := h₁ d1
    have e1 : dist (Du b z) (Du s z) < lam := e1'
    exact le_of_lt e1
  · have d3 : dist (b, x) (s, z) < η₂ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
      refine ⟨hb2, hx.trans_lt ?_⟩
      have : min η₁ η₂ ≤ η₂ := min_le_right _ _
      linarith
    have e1' := h₂ d3
    have e1 : dist (D2u b x) (D2u s z) < lam / 2 := e1'
    have := dist_triangle_right (D2u b x) (D2u b z) (D2u s z)
    linarith

/-- Comparison of the generators at two times (generic phase space). -/
theorem generator_compare (A A' : X →L[ℝ] ℝ) (Q Q' : X →L[ℝ] X →L[ℝ] ℝ) (V : X)
    (e : Fin 3 → X) (he : ∀ i, ‖e i‖ ≤ 1) {lam ν : ℝ} (hν : 0 ≤ ν) (hA : dist A A' ≤ lam)
    (hQ : dist Q Q' ≤ lam / 2) :
    |(A V + ν * ∑ i, Q (e i) (e i)) - (A' V + ν * ∑ i, Q' (e i) (e i))| ≤
      lam * ‖V‖ + 3 * ν * lam := by
  have hlam : 0 ≤ lam := dist_nonneg.trans hA
  have h1 : |A V - A' V| ≤ lam * ‖V‖ := by
    have h := (A - A').le_opNorm V
    have hd := dist_eq_norm A A'
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hd ▸ hA) (norm_nonneg _))
  have h2 : ∀ i, |Q (e i) (e i) - Q' (e i) (e i)| ≤ lam := by
    intro i
    have h := (Q - Q').le_opNorm₂ (e i) (e i)
    have hd := dist_eq_norm Q Q'
    rw [Real.norm_eq_abs] at h
    have hQ' : ‖Q - Q'‖ ≤ lam / 2 := hd ▸ hQ
    have := he i
    refine h.trans ?_
    calc ‖Q - Q'‖ * ‖e i‖ * ‖e i‖ ≤ (lam / 2) * 1 * 1 := by gcongr
      _ ≤ lam := by linarith
  have h3 : |∑ i, Q (e i) (e i) - ∑ i, Q' (e i) (e i)| ≤ 3 * lam := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |Q (e i) (e i) - Q' (e i) (e i)| ≤ ∑ _i : Fin 3, lam :=
          Finset.sum_le_sum fun i _ => h2 i
      _ = 3 * lam := by simp
  have e' : (A V + ν * ∑ i, Q (e i) (e i)) - (A' V + ν * ∑ i, Q' (e i) (e i)) =
      (A V - A' V) + ν * (∑ i, Q (e i) (e i) - ∑ i, Q' (e i) (e i)) := by ring
  rw [e']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hν]
  nlinarith

end GenericModuli

set_option maxHeartbeats 1600000 in
/-- **`pres_backward_equation`** (the corresponding source passage; closes the SOURCE_GAP): at fixed `a, j`, the transition
function `u(s, z) = P_{s,t} φ (z)` is `C^{1,2}` on `(0, t) × ℝ⁶` with bounded phase derivatives
of order one and two (`Du`, `D²u` jointly continuous on `[t - T, t] × ℝ⁶`), and solves the
prescribed backward equation `∂ₛ u + v · ∇_y u + E · ∇_v u + ν Δ_v u = 0`. -/
theorem pres_backward_equation {B B₂ T A₀ A₁ A₂ M : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ, 0 ≤ ν →
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) → ∀ t : ℝ, t ≤ T →
      ∃ (Du : ℝ → Phase → Phase →L[ℝ] ℝ) (D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)),
        Continuous (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t φ p.2) ∧
        ContinuousOn (uncurry Du) (Icc (t - T) t ×ˢ univ) ∧
        ContinuousOn (uncurry D2u) (Icc (t - T) t ×ˢ univ) ∧
        (∀ s ∈ Icc (t - T) t, ∀ z,
          HasFDerivAt (presTransition P Bm ν E s t φ) (Du s z) z ∧
          HasFDerivAt (Du s) (D2u s z) z ∧
          |presTransition P Bm ν E s t φ z| ≤ A₀ ∧ ‖Du s z‖ ≤ C₁ ∧ ‖D2u s z‖ ≤ C₂) ∧
        ∀ s ∈ Ioo 0 t, ∀ z : Phase,
          HasDerivAt (fun r => presTransition P Bm ν E r t φ z)
            (-(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i))) s := by
  obtain ⟨C₁, C₂, hcont⟩ := pres_backward_cont.{u} (B := B) (B₂ := B₂) (T := T) (A₀ := A₀)
    (A₁ := A₁) (A₂ := A₂) hB
  refine ⟨C₁, C₂, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE D2E hE hD2 hD2c hM hDE hD2E φ hφ hφ0 hφ1 hφ2 t htT
  obtain ⟨Du, D2u, hu_c, hDu_c, hD2u_c, hprops⟩ :=
    hcont P Bm hBm ν hE hD2 hD2c hDE hD2E φ hφ hφ0 hφ1 hφ2 t
  refine ⟨Du, D2u, hu_c, hDu_c, hD2u_c, hprops, ?_⟩
  intro s hs z
  -- data
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hK : ∀ r x x', ‖E r x - E r x'‖ ≤ B * ‖x - x'‖ := fun r x x' =>
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hE.hasFDerivAt r y).hasFDerivWithinAt) (fun y _ => hDE r y) trivial trivial
  have hmemS : ∀ b, 0 ≤ b → b ≤ t → b ∈ Icc (t - T) t := fun b hb hbt =>
    ⟨by linarith [hs.1, hs.2, htT], hbt⟩
  have ht0 : 0 ≤ t := by linarith [hs.1, hs.2]
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hprops t (hmemS t ht0 le_rfl) z).2.2.2.1
  have hC₂0 : 0 ≤ C₂ :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hprops t (hmemS t ht0 le_rfl) z).2.2.2.2
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  set V := phase z.vel (E s z.pos) with hVdef
  set L := Du s z V + ν * ∑ i, D2u s z (velE i) (velE i) with hLdef
  set u : ℝ → ℝ := fun r => presTransition P Bm ν E r t φ z with hu
  -- continuity data at `(s, z)`
  have hSnhds : Icc (t - T) t ×ˢ (univ : Set Phase) ∈ 𝓝 (s, z) := by
    refine prod_mem_nhds (Icc_mem_nhds ?_ hs.2) univ_mem
    linarith [hs.1, htT]
  have hDuc : ContinuousAt (uncurry Du) (s, z) := hDu_c.continuousAt hSnhds
  have hD2uc : ContinuousAt (uncurry D2u) (s, z) := hD2u_c.continuousAt hSnhds
  have hEc : ContinuousAt (uncurry E) (s, z.pos) := hE.continuous.continuousAt
  -- the slope estimate
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set S0 := C₁ + C₁ * (1 + B) + 3 * C₂ * ν + 12 * ν + ‖V‖ + 3 * ν + 1 with hS0
  have hS0p : 0 < S0 := by positivity
  set lam := min 1 (ε / (4 * S0)) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (by positivity)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlamS : lam * S0 ≤ ε / 4 := by
    have := min_le_right 1 (ε / (4 * S0))
    calc lam * S0 ≤ ε / (4 * S0) * S0 := by gcongr
      _ = ε / 4 := by field_simp
  -- moduli of continuity
  obtain ⟨η₂, hη₂, hmodu⟩ := exists_moduli Du D2u hDuc hD2uc hlam0
  have hη₁ : (0 : ℝ) < η₂ := hη₂
  obtain ⟨η₃, hη₃, hη₃'⟩ := Metric.continuousAt_iff.1 hEc lam hlam0
  set δ := η₂ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set Ck := C₁ * (M + B * (‖z.vel‖ + M)) + C₁ * (1 + B) * (108 * ν ^ 2 / lam ^ 3) +
    C₂ / 2 * (1 / lam + 1) * genβ M B ν ‖z.vel‖ + 2 * genβ M B ν ‖z.vel‖ +
    2 * C₂ * (864 * ν ^ 2 + 8 * genγ M B ν ‖z.vel‖) / δ ^ 2 with hCk
  have hβ : 0 ≤ genβ M B ν ‖z.vel‖ := by unfold genβ; positivity
  have hγ : 0 ≤ genγ M B ν ‖z.vel‖ := by unfold genγ; positivity
  have hCk0 : 0 ≤ Ck := by positivity
  set ρ := min (min s (t - s)) (min (min 1 (η₂ / 2)) (min (δ) (min (η₃ / 2)
    (ε / (4 * (Ck + 1)))))) with hρ
  have hρ0 : 0 < ρ := by
    have h1 : 0 < s := hs.1
    have h2 : 0 < t - s := by linarith [hs.2]
    positivity
  have hρs : ρ ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hρts : ρ ≤ t - s := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρη₁ : ρ ≤ η₂ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρη₃ : ρ ≤ η₃ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρCk : ρ ≤ ε / (4 * (Ck + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the key estimate for `{a, b}` near `s`
  have key : ∀ a b : ℝ, a < b → s - ρ ≤ a → b ≤ s + ρ → (a = s ∨ b = s) →
      |(∫ ω, presTransition P Bm ν E b t φ (presFlow E (noisePath Bm ν ω) a z b) ∂P -
        presTransition P Bm ν E b t φ z) / (b - a) - L| < ε := by
    intro a b hab ha hb hab_s
    have ha0 : 0 ≤ a := by linarith
    have hbt : b ≤ t := by linarith
    have hk1 : b - a ≤ 1 := by
      rcases hab_s with h | h <;> subst h <;> linarith
    have hkρ : b - a ≤ ρ := by
      rcases hab_s with h | h <;> subst h <;> linarith
    have hbS := hmemS b (by linarith) hbt
    have hbs : |b - s| < η₂ := by
      rw [abs_lt]; constructor <;> linarith [hρδ, hδ]
    obtain ⟨hDub, hD2ub, hmod'⟩ := hmodu b hbs
    have hmod : ∀ x ∈ closedBall z δ, ‖D2u b x - D2u b z‖ ≤ lam := fun x hx => by
      have h := hmod' x (mem_closedBall.1 hx)
      have hd := dist_eq_norm (D2u b x) (D2u b z)
      exact hd ▸ h
    have hεE : ∀ τ ∈ Icc a b, ‖E τ z.pos - E s z.pos‖ ≤ lam := by
      intro τ hτ
      have h1 : dist (τ, z.pos) (s, z.pos) < η₃ := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, abs_lt]
        exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hη₃⟩
      have h2 := hη₃' h1
      have h3 : dist (E τ z.pos) (E s z.pos) < lam := h2
      rw [dist_eq_norm] at h3
      exact le_of_lt h3
    obtain ⟨hfb, hf'b, hf0b, -, -⟩ := hprops b hbS z
    have hgen := gen_estimate (P := P) hBm hν hgp hgpe hE.toIsLipSpaceField hM hB hK
      (f := presTransition P Bm ν E b t φ) (f' := Du b) (f'' := D2u b)
      (fun x => (hprops b hbS x).1) (fun x => (hprops b hbS x).2.1)
      (fun x => (hprops b hbS x).2.2.1) (fun x => (hprops b hbS x).2.2.2.1)
      (fun x => (hprops b hbS x).2.2.2.2) ha0 hab hk1 z s hlam1 hεE hlam0 hδ0 hmod
    have hgae : ∫ ω, presTransition P Bm ν E b t φ (presFlow E (noisePath Bm ν ω) a z b) ∂P =
        ∫ ω, presTransition P Bm ν E b t φ (presFlow E (gp ω) a z b) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hgpe] with ω hω
      rw [hω]
    rw [hgae]
    -- comparison `L_b` vs `L`
    have hvelE : ∀ i, ‖velE i‖ ≤ 1 := fun i =>
      (norm_phase_zero_le _).trans (by rw [EuclideanSpace.norm_single, norm_one])
    have hLb : |(Du b z V + ν * ∑ i, D2u b z (velE i) (velE i)) - L| ≤
        lam * ‖V‖ + 3 * ν * lam :=
      generator_compare (Du b z) (Du s z) (D2u b z) (D2u s z) V velE hvelE hν hDub hD2ub
    have hgb := genBound_le (M := M) (K := B) (ν := ν) (vn := ‖z.vel‖) (C₁ := C₁) (C₂ := C₂)
      (θ := lam) (δ := δ) (ε₂ := lam) (εE := lam) (k := b - a) hM0 hB hν (norm_nonneg _) hC₁0
      hC₂0 hlam0 hlam1 (by linarith) hk1
    have hkCk : (b - a) * Ck ≤ ε / 4 := by
      have h1 : (b - a) * Ck ≤ ε / (4 * (Ck + 1)) * (Ck + 1) :=
        mul_le_mul (hkρ.trans hρCk) (by linarith) hCk0 (by positivity)
      have h2 : ε / (4 * (Ck + 1)) * (Ck + 1) = ε / 4 := by
        field_simp
      linarith
    have hfirst : C₁ * lam + C₁ * (1 + B) * lam + 3 * C₂ * ν * lam + 12 * ν * lam +
        (lam * ‖V‖ + 3 * ν * lam) ≤ ε / 4 := by
      have : C₁ * lam + C₁ * (1 + B) * lam + 3 * C₂ * ν * lam + 12 * ν * lam +
          (lam * ‖V‖ + 3 * ν * lam) ≤ lam * S0 := by
        rw [hS0]; nlinarith
      linarith
    calc |(∫ ω, presTransition P Bm ν E b t φ (presFlow E (gp ω) a z b) ∂P -
          presTransition P Bm ν E b t φ z) / (b - a) - L|
        ≤ |(∫ ω, presTransition P Bm ν E b t φ (presFlow E (gp ω) a z b) ∂P -
            presTransition P Bm ν E b t φ z) / (b - a) -
              (Du b z V + ν * ∑ i, D2u b z (velE i) (velE i))| +
          |(Du b z V + ν * ∑ i, D2u b z (velE i) (velE i)) - L| := abs_sub_le _ _ _
      _ ≤ genBound M B ν ‖z.vel‖ C₁ C₂ lam δ lam lam (b - a) + (lam * ‖V‖ + 3 * ν * lam) :=
          add_le_add hgen hLb
      _ < ε := by rw [← hCk] at hgb; linarith
  -- the two one-sided cases
  refine ⟨ρ, hρ0, fun h hh hdist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  have hh0 : h ≠ 0 := hh
  rw [Real.dist_eq, smul_eq_mul]
  rcases lt_or_gt_of_ne hh0 with hneg | hpos
  · -- `h < 0`: `a = s + h`, `b = s`
    have hmk := pres_markov hBm ν hE.toIsLipSpaceField hφ.continuous hφ0
      (s := s + h) (r := s) (t := t) (by linarith [abs_lt.1 hdist, hρs]) (by linarith)
      hs.2.le z
    have hk := key (s + h) s (by linarith) (by linarith [abs_lt.1 hdist]) (by linarith) (Or.inr rfl)
    have e : h⁻¹ * (u (s + h) - u s) - -L =
        -((∫ ω, presTransition P Bm ν E s t φ (presFlow E (noisePath Bm ν ω) (s + h) z s) ∂P -
          presTransition P Bm ν E s t φ z) / (s - (s + h)) - L) := by
      simp only [hu]
      rw [hmk]
      have : s - (s + h) = -h := by ring
      rw [this]; field_simp; ring
    rw [e, abs_neg]; exact hk
  · -- `h > 0`: `a = s`, `b = s + h`
    have hmk := pres_markov hBm ν hE.toIsLipSpaceField hφ.continuous hφ0
      (s := s) (r := s + h) (t := t) hs.1.le (by linarith)
      (by linarith [abs_lt.1 hdist, hρts]) z
    have hk := key s (s + h) (by linarith) (by linarith) (by linarith [abs_lt.1 hdist]) (Or.inl rfl)
    have e : h⁻¹ * (u (s + h) - u s) - -L =
        -((∫ ω, presTransition P Bm ν E (s + h) t φ (presFlow E (noisePath Bm ν ω) s z (s + h)) ∂P -
          presTransition P Bm ν E (s + h) t φ z) / (s + h - s) - L) := by
      simp only [hu]
      rw [hmk]
      have : s + h - s = h := by ring
      rw [this]; field_simp; ring
    rw [e, abs_neg]; exact hk

end TerminalFieldCoulomb.Prescribed
