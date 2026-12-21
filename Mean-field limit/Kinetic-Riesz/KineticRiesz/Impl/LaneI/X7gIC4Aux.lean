module

public import KineticRiesz.Impl.LaneI.X7gIC3b
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Bnd
public import KineticRiesz.Impl.LaneI.X7gIC3Flow
public import KineticRiesz.Impl.LaneI.X7gIC3Slice
public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import KineticRiesz.Impl.LaneD.X7gEnergyK
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Statement-independent slice facts for the Serre step (IC.4 and IC.5)

For a smooth solution with its characteristic flow: the pointwise sup bound `f_t <= B` of the initial datum `f_0 <= B`,
unit mass of every slice, the kinetic energy bound in real form (from GP.3), and the boundary-variation bound
`|int sum_i A_h(0,i) Psi_i dx| <= M ((1 + d/2) m + K/2)` for a test field bounded by `M`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC4Aux

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg

theorem flow_sup_le {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {B : ℝ}
    (hB : ∀ z, f₀ z ≤ B) : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w ≤ B := by
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  intro u hu w
  have h := hconst u hu (Yi u w)
  rw [(hinv u).2 w] at h
  rw [h]
  exact hB _

/-- Every slice `f_t` (`0 ≤ t ≤ b`) is continuous, nonnegative, supported in a ball of radius `R`, with the push-forward
identity; also the mass is that of `f_0`. -/
theorem slice_facts {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) b, Continuous (f t) ∧ (∀ w, 0 ≤ f t w) ∧
      (∀ w, f t w ≠ 0 → ‖w‖ ≤ R) ∧ ∫ w, f t w = ∫ z, f₀ z := by
  obtain ⟨R, C, hR0, hC0, hnn, hsupp, hbd, hpush⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC3Flow.flow_facts hs hf0 hc₀ hb hf hΦ
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  refine ⟨R, hR0, fun t ht => ⟨?_, hnn t ht, hsupp t ht, ?_⟩⟩
  · exact (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  · have h := hpush t ht (fun _ => (1 : ℝ))
    simpa using h

/-- GP.3 in real form: `int |v|^2 f_t <= E` when the initial energy is at most `E`. -/
theorem kinetic_real_le {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {E : ℝ}
    (hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
      rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) : ∫ w, ‖w.2‖ ^ 2 * f t w ≤ E := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  obtain ⟨R, hR0, hall⟩ := slice_facts hs hf0 hc₀ hb hf hΦ
  obtain ⟨hcont, hnn, hsupp, -⟩ := hall t ht
  have hcs : HasCompactSupport (f t) :=
    KineticRiesz.Impl.LaneI.X7gIC3Slice.compactSupport_of_vanish hsupp
  have hint : Integrable (fun w : Phase d => ‖w.2‖ ^ 2 * f t w) :=
    ((continuous_snd.norm.pow 2).mul hcont).integrable_of_hasCompactSupport hcs.mul_left
  have hG := KineticRiesz.Impl.LaneD.X7g.kineticPart_le_initial_energy hs0 hsd hf0 hb hf hΦ hc₀ ht
  have hK0 : 0 ≤ ∫ z, ‖z.2‖ ^ 2 * f₀ z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hf0 z)
  have hU0 : 0 ≤ ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) := by
    refine integral_nonneg fun q => mul_nonneg ?_ (mul_nonneg (hf0 _) (hf0 _))
    unfold rieszPotential
    rw [if_neg hs0.ne']
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs0.le
  have h1 : ENNReal.ofReal (∫ w, ‖w.2‖ ^ 2 * f t w) ≤
      ENNReal.ofReal ((∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun w => mul_nonneg (sq_nonneg _) (hnn w))]
    exact hG
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg hK0 hU0)] at h1
  linarith

/-- Boundary variation: for a continuous, nonnegative, compactly supported phase function `φ` and a test field
bounded by `M`, `|∫ Σ_i A_φ(0,i) Ψ_i| ≤ M ((1 + d/2) m + K/2)` with `m = ∫ φ`, `K = ∫ |v|² φ`. -/
theorem boundary_var {d : ℕ} {φ : Phase d → ℝ} (hφc : Continuous φ) (hφ0 : ∀ z, 0 ≤ φ z) {R : ℝ}
    (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) {Ψu : Pos d → Fin (d + 1) → ℝ}
    (hΨu : ∀ i, Continuous fun x => Ψu x i) {M : ℝ} (hM : ∀ x i, |Ψu x i| ≤ M) :
    |∫ x, ∑ i, phaseMat (fun v => φ (x, v)) 0 i * Ψu x i| ≤
      M * ((1 + (d : ℝ) / 2) * (∫ w, φ w) + (1 / 2) * ∫ w, ‖w.2‖ ^ 2 * φ w) := by
  have hcs : HasCompactSupport φ := KineticRiesz.Impl.LaneI.X7gIC3Slice.compactSupport_of_vanish hR
  have hint : Integrable φ := hφc.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun w : Phase d => ‖w.2‖ ^ 2 * φ w) :=
    ((continuous_snd.norm.pow 2).mul hφc).integrable_of_hasCompactSupport hcs.mul_left
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  rw [← KineticRiesz.Impl.LaneI.X7gIC3.boundary_form hφc hR hΨu]
  have hsumabs : ∀ v : Pos d, ∑ i, |augVec v i| ≤ 1 + (d : ℝ) / 2 + ‖v‖ ^ 2 / 2 := by
    intro v
    rw [Fin.sum_univ_succ]
    simp only [augVec, Fin.cons_zero, Fin.cons_succ, abs_one]
    have h1 : ∀ k : Fin d, |v k| ≤ (1 + ‖v k‖ ^ 2) / 2 := fun k => by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|v k| - 1)]
    have h2 : ∑ k : Fin d, |v k| ≤ ∑ k : Fin d, (1 + ‖v k‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun k _ => h1 k
    have h3 : ∑ k : Fin d, (1 + ‖v k‖ ^ 2) / 2 = (d : ℝ) / 2 + ‖v‖ ^ 2 / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    linarith
  have hpt : ∀ w : Phase d, ‖φ w * ∑ i, augVec w.2 i * Ψu w.1 i‖ ≤
      M * ((1 + (d : ℝ) / 2) * φ w + (1 / 2) * (‖w.2‖ ^ 2 * φ w)) := by
    intro w
    have h0 := hφ0 w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    have hsum : |∑ i, augVec w.2 i * Ψu w.1 i| ≤ M * (1 + (d : ℝ) / 2 + ‖w.2‖ ^ 2 / 2) := by
      calc |∑ i, augVec w.2 i * Ψu w.1 i| ≤ ∑ i, |augVec w.2 i * Ψu w.1 i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |augVec w.2 i| * M := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM _ i) (abs_nonneg _)
        _ = (∑ i, |augVec w.2 i|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + (d : ℝ) / 2 + ‖w.2‖ ^ 2 / 2) * M := mul_le_mul_of_nonneg_right (hsumabs _) hM0
        _ = M * (1 + (d : ℝ) / 2 + ‖w.2‖ ^ 2 / 2) := mul_comm _ _
    calc φ w * |∑ i, augVec w.2 i * Ψu w.1 i| ≤ φ w * (M * (1 + (d : ℝ) / 2 + ‖w.2‖ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hsum h0
      _ = M * ((1 + (d : ℝ) / 2) * φ w + (1 / 2) * (‖w.2‖ ^ 2 * φ w)) := by ring
  have hbint : Integrable fun w : Phase d =>
      M * ((1 + (d : ℝ) / 2) * φ w + (1 / 2) * (‖w.2‖ ^ 2 * φ w)) :=
    ((hint.const_mul _).add (hint2.const_mul _)).const_mul _
  have h := norm_integral_le_of_norm_le hbint (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hint.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul]

end KineticRiesz.Impl.LaneI.X7gIC4Aux
