import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqDominate
import TerminalFieldCoulomb.Hierarchy.LqEpsLimit
import TerminalFieldCoulomb.Hierarchy.FluxMassCast
import TerminalFieldCoulomb.Hierarchy.SmoothRegularity
import TerminalFieldCoulomb.Hierarchy.MarginalUnifClamped

/-!
# Residual-free `int_a`, `bound_a`, `bound_bd` and integrated `L^q` identity
(`hier_smooth_regularity`, the corresponding source passage; A49(c), A52(3), A55(c))

* `norm_fderiv_expWt_le_poly`: `‖D(e^φ H)‖ ≤ A(L + 1)(1 + ‖Z‖)^{n+1}(|H| + ‖DH‖)`.
* `lq_bounds_of_families`: for abstract limit families, `hia`, `hKa` (one `K` on `[0, T]`) and
  `hKb` (`cₙ = C_χ K_b c_S/(n + 1) → 0`) from `abs_lqA'_le_poly`, `lqBdMajor_le_poly` and uniform
  weighted masses at `p = n⌈q⌉ + 2n + 2`.
* `lqCast_bounds`: the concrete `hia`, `hKa`, `hKb` for `lqACast`/`lqBdCast` (`n = 16k`), from
  `markedMarginal_unif_clamped`, `flux_polyWeight_unif_cast`, the weight pieces of
  `LqWeightPieces`, and cutoffs with `‖Dχₙ‖ ≤ C_χ/(n + 1)`.
* `lq_integrated_identity_cast_rf`: `lq_integrated_identity_cast` with no residual hypotheses; the
  cutoffs come from `exists_cutoff_family_fd`. Added hypothesis on the free pair weight `Gp`: a
  bounded force (`DGp = −⟨K_G, ·⟩`, `‖K_G‖ ≤ B_K`), true of the source's `G_L`.
* `lq_integrated_identity_cast_GL`: the same for `Gp = G_L = Φ_ζ − Φ_a`, `ζ < a`, with no added
  hypothesis.
* `hier_smooth_regularity_rf`: `hier_smooth_regularity` with conjunct (E) residual-free.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Abstract

variable {k : ℕ}

/-- `‖D(e^φ H)‖ ≤ A(L + 1)(1 + ‖Z‖)^{n+1}(|H| + ‖DH‖)` from `e^φ ≤ A(1 + ‖Z‖)^n`,
`‖Dφ‖ ≤ L(1 + ‖Z‖)`. -/
theorem norm_fderiv_expWt_le_poly {φ H : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1}
    (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z) {A L : ℝ} {n : ℕ} (hA : 0 ≤ A)
    (hL : 0 ≤ L) (he : Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n)
    (hDφ : ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖)) :
    ‖fderiv ℝ (expWt φ H) Z‖ ≤
      A * (L + 1) * (1 + ‖Z‖) ^ (n + 1) * (|H Z| + ‖fderiv ℝ H Z‖) := by
  rw [fderiv_expWt_eq hφ hH]
  set x := 1 + ‖Z‖ with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
  have hxn : 0 ≤ x ^ n := by positivity
  have hxnn : x ^ n ≤ x ^ (n + 1) := pow_le_pow_right₀ hx1 (Nat.le_succ n)
  have hxs : x ^ (n + 1) = x ^ n * x := pow_succ x n
  set e := Real.exp (φ Z)
  have he0 : 0 < e := Real.exp_pos _
  have hDH := norm_nonneg (fderiv ℝ H Z)
  have hHa := abs_nonneg (H Z)
  have t1 : ‖e • fderiv ℝ H Z‖ ≤ A * x ^ (n + 1) * ‖fderiv ℝ H Z‖ := by
    rw [norm_smul, Real.norm_of_nonneg he0.le]
    calc e * ‖fderiv ℝ H Z‖ ≤ A * x ^ n * ‖fderiv ℝ H Z‖ := mul_le_mul_of_nonneg_right he hDH
      _ ≤ _ := by gcongr
  have t2 : ‖H Z • (e • fderiv ℝ φ Z)‖ ≤ A * L * x ^ (n + 1) * |H Z| := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg he0.le, Real.norm_eq_abs]
    calc |H Z| * (e * ‖fderiv ℝ φ Z‖) ≤ |H Z| * (A * x ^ n * (L * x)) := by gcongr
      _ = A * L * x ^ (n + 1) * |H Z| := by rw [hxs]; ring
  have hAx : 0 ≤ A * x ^ (n + 1) := by positivity
  calc _ ≤ ‖e • fderiv ℝ H Z‖ + ‖H Z • (e • fderiv ℝ φ Z)‖ := norm_add_le _ _
    _ ≤ A * x ^ (n + 1) * ‖fderiv ℝ H Z‖ + A * L * x ^ (n + 1) * |H Z| := add_le_add t1 t2
    _ ≤ _ := by
        have h1 : A * L * x ^ (n + 1) * ‖fderiv ℝ H Z‖ ≥ 0 := by positivity
        have h2 : A * x ^ (n + 1) * |H Z| ≥ 0 := by positivity
        nlinarith

/-- **`int_a`, `bound_a`, `bound_bd` for abstract limit families** (`hier_smooth_regularity`,
the corresponding source passage): pointwise polynomial control of the weight `e^φ` and the fields, uniform sup bounds
`c₀, c₁` on `H(r), DH(r)`, uniform `(1 + ‖Z‖)^p`-weighted masses of `H, DH, J, C, B`
(`p = n⌈q⌉ + 2n + 2`), and cutoffs with `‖Dχₙ‖ ≤ C_χ/(n + 1)` give integrability of `a′(r)`, one
constant `K` with `∫|a′(r)| ≤ K` on `[0, T]` and `cₙ → 0` with `∫|bd′ₙ(r)| ≤ cₙ`. -/
theorem lq_bounds_of_families {T ν q : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hq : 2 ≤ q) {n : ℕ}
    {A L R M c0 c1 dH dD dJ dC dB : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R) (hM : 0 ≤ M)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Differentiable ℝ φ)
    (he : ∀ Z, Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n)
    (hDφ : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖))
    (hΔφ : ∀ Z, |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤ M)
    {H : ℝ → (Fin k → Phase1) → ℝ} {rf : ℝ → (Fin k → Phase1) → Fin k → Phase1}
    {J C : ℝ → (Fin k → Phase1) → Fin k → Space} {Bs : ℝ → (Fin k → Phase1) → ℝ}
    (hH1 : ∀ r ∈ Icc 0 T, ContDiff ℝ 1 (H r)) (hH0 : ∀ r ∈ Icc 0 T, ∀ Z, 0 ≤ H r Z)
    (hHc : ∀ r ∈ Icc 0 T, ∀ Z, ‖H r Z‖ ≤ c0) (hDHc : ∀ r ∈ Icc 0 T, ∀ Z, ‖fderiv ℝ (H r) Z‖ ≤ c1)
    (hrf : ∀ r ∈ Icc 0 T, ∀ Z, ‖rf r Z‖ ≤ R * (1 + ‖Z‖))
    (hHm : ∀ r ∈ Icc 0 T, Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖H r Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖H r Z‖ ≤ dH)
    (hDm : ∀ r ∈ Icc 0 T,
      Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖fderiv ℝ (H r) Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖fderiv ℝ (H r) Z‖ ≤ dD)
    (hJm : ∀ r ∈ Icc 0 T, ∀ i,
      Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖J r Z i‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖J r Z i‖ ≤ dJ)
    (hCm : ∀ r ∈ Icc 0 T, ∀ i,
      Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖C r Z i‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖C r Z i‖ ≤ dC)
    (hBm : ∀ r ∈ Icc 0 T,
      Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Bs r Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Bs r Z‖ ≤ dB)
    (hma : ∀ r ∈ Icc 0 T, AEStronglyMeasurable (lqA' ν φ (H r) (rf r) (J r) (C r) (Bs r)
      (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q)))
    {χ : ℕ → (Fin k → Phase1) → ℝ} {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχD : ∀ (n : ℕ) Z, ‖fderiv ℝ (χ n) Z‖ ≤ Cχ / ((n : ℝ) + 1))
    (hmb : ∀ j, ∀ r ∈ Icc 0 T, AEStronglyMeasurable (lqBd' ν φ (H r) (χ j) (rf r) (J r) (C r)
      (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))) :
    (∀ r ∈ Icc 0 T, Integrable (lqA' ν φ (H r) (rf r) (J r) (C r) (Bs r)
      (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q))) ∧
    (∃ K : ℝ, ∀ r ∈ Icc 0 T, ∫ Z, |lqA' ν φ (H r) (rf r) (J r) (C r) (Bs r)
      (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q) Z|
        ≤ K) ∧
    (∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ j, ∀ r ∈ Icc 0 T,
      ∫ Z, |lqBd' ν φ (H r) (χ j) (rf r) (J r) (C r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q) Z| ≤ c j) := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hc0 : 0 ≤ c0 := (norm_nonneg _).trans (hHc 0 h0T 0)
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hDHc 0 h0T 0)
  have hCD : 0 ≤ A * (L + 1) := by positivity
  obtain ⟨Ka, hKa0, hKa⟩ := abs_lqA'_le_poly (k := k) hν hq n hA hc0 hc1 hL hR hCD hM
  obtain ⟨Kb, hKb0, hKb⟩ := lqBdMajor_le_poly (k := k) (ν := ν) hq n hA hc0 hL hR
  have hS : ∀ r ∈ Icc 0 T, (Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
      (|H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖) + |Bs r Z|)) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
        (|H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖) + |Bs r Z|) ≤
        dH + dD + k * (dJ + dC) + dB := fun r hr =>
    integrable_polyWeight_domSum (DH := fun Z => fderiv ℝ (H r) Z) (hHm r hr).1 (hHm r hr).2
      (hDm r hr).1 (hDm r hr).2 (fun i => (hJm r hr i).1) (fun i => (hJm r hr i).2)
      (fun i => (hCm r hr i).1) (fun i => (hCm r hr i).2) (hBm r hr).1 (hBm r hr).2
  have hHle : ∀ r ∈ Icc 0 T, ∀ Z, H r Z ≤ c0 := fun r hr Z =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hHc r hr Z)
  have hA' := integrable_abs_le_of_poly_dom (T := T) (K := Ka) (n * ⌈q⌉₊ + 2 * n + 2)
    (f := fun r => lqA' ν φ (H r) (rf r) (J r) (C r) (Bs r)
      (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q))
    (S := fun r Z => |H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖) + |Bs r Z|)
    hKa0 hma (fun r hr => (hS r hr).1) (fun r hr => (hS r hr).2)
    (fun r hr Z => hKa φ (H r) (rf r) (J r) (C r) (Bs r) Z (hH0 r hr Z) (hHle r hr Z)
      (hDHc r hr Z) (he Z) (hDφ Z)
      (norm_fderiv_expWt_le_poly (hφ Z) ((hH1 r hr).differentiable one_ne_zero Z) hA hL (he Z) (hDφ Z))
      (hrf r hr Z) (hΔφ Z))
  refine ⟨fun r hr => (hA' r hr).1, ⟨_, fun r hr => (hA' r hr).2⟩, ?_⟩
  set cS := dH + dD + k * (dJ + dC) + dB
  refine ⟨fun j => Cχ / ((j : ℝ) + 1) * Kb * cS, ?_, fun j r hr => ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Cχ * Kb * cS)
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    ring
  · have hj : 0 ≤ Cχ / ((j : ℝ) + 1) := by positivity
    have hB := integrable_abs_le_of_poly_dom (T := T) (K := Cχ / ((j : ℝ) + 1) * Kb)
      (n * ⌈q⌉₊ + 2 * n + 2)
      (f := fun r => lqBd' ν φ (H r) (χ j) (rf r) (J r) (C r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))
      (S := fun r Z => |H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖) + |Bs r Z|)
      (mul_nonneg hj hKb0) (hmb j) (fun r hr => (hS r hr).1) (fun r hr => (hS r hr).2)
      (fun r hr Z => by
        have h1 := abs_lqBd'_le ν φ (H r) (χ j) (rf r) (J r) (C r)
          (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q) Z
        have h2 := hKb φ (H r) (rf r) (J r) (C r) Z (hH0 r hr Z) (hHle r hr Z) (he Z) (hDφ Z)
          (hrf r hr Z)
        have h3 := lqBdMajor_nonneg ν φ (H r) (rf r) (J r) (C r)
          (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q) Z
        have hx : 0 ≤ (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) := by positivity
        have hBa := abs_nonneg (Bs r Z)
        have hD := hχD j Z
        have hDn := norm_nonneg (fderiv ℝ (χ j) Z)
        calc _ ≤ ‖fderiv ℝ (χ j) Z‖ * lqBdMajor ν φ (H r) (rf r) (J r) (C r)
              (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q)
              (fun x => (q - 1) * x ^ q) Z := h1
          _ ≤ Cχ / ((j : ℝ) + 1) * (Kb * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
              (|H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖))) :=
            mul_le_mul hD h2 h3 hj
          _ ≤ Cχ / ((j : ℝ) + 1) * (Kb * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
              (|H r Z| + ‖fderiv ℝ (H r) Z‖ + ∑ i, (‖J r Z i‖ + ‖C r Z i‖) + |Bs r Z|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hKb0 hx)) hj
          _ = _ := by ring)
      r hr
    exact hB.2

end Abstract


section Concrete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`int_a`, `bound_a`, `bound_bd` for the concrete level-cast data** (`hier_smooth_regularity`, the corresponding source passage; A52(3), A55(c)). For the integrands `lqACast`, `lqBdCast` of
`lq_integrated_identity_cast` with weight `P_k = retWeight N Gp` (`n = 16k`), where `Gp` has a
bounded force (`DGp = −⟨K_G, ·⟩`, `‖K_G‖ ≤ B_K`) and the cutoffs satisfy `‖Dχₙ‖ ≤ C_χ/(n + 1)`. -/
theorem lqCast_bounds [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (hGcont : ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ))
    (hreg : ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ))
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ}
    (hGB : ∀ x, Gp x ≤ BG) {KG : Space → Space}
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) {BK : ℝ} (hBK : ∀ x, ‖KG x‖ ≤ BK)
    {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχD : ∀ (n : ℕ) Z, ‖fderiv ℝ (χ n) Z‖ ≤ Cχ / ((n : ℝ) + 1)) :
    (∀ r ∈ Icc 0 T, Integrable (lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r)
      (volume : Measure (Fin k → Phase1))) ∧
    (∃ K : ℝ, ∀ r ∈ Icc 0 T,
      ∫ x, |lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x| ≤ K) ∧
    (∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T,
      ∫ x, |lqBdCast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E χ n r x| ≤ c n) := by
  have hT0 : 0 ≤ T := hT.le
  have hφ := contDiff_logWeight (N := N) (k := k) hGp hGp0
  obtain ⟨hma, hmbd⟩ := fixedChi_marked_measurable_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM
    hν hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
    hφ hq hχ hχc hχ0
  have hwm : ∀ s ∈ Icc 0 T, Measurable (w s) := fun s hs =>
    (isC12On_continuous_slice hw hs).measurable
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, hH⟩ := markedMarginal_unif_clamped (P := P) k m hkm hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT0 Ψ hΨ hjm hwm hwB
    (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)
  obtain ⟨dJ, dC, dB, hF⟩ := flux_polyWeight_unif_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM
    ν hY₀ hY hG₀ hG₀s hlaw hG₀σ hT0 Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB
    (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)
  obtain ⟨K, hK0, hK⟩ := exists_norm_kLoc_le hψ hζ ha
  have hME : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hBG : 0 ≤ BG := (hGp0 0).trans (hGB 0)
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  have hres := lq_bounds_of_families (k := k) (T := T) (ν := ν) (q := q) hT0 hν hq (n := 16 * k)
    (A := (2 + 2 * k * BG) ^ (8 * k)) (L := 32 * k + 32 * (k : ℝ) ^ 2 * BK)
    (R := 1 + ME + k * K) (M := 48 * k) (c0 := c₀) (c1 := c₁)
    (dH := max d₀ 0) (dD := max d₁ 0) (dJ := dJ) (dC := dC) (dB := dB)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (φ := logWeight N Gp) (hφ.differentiable two_ne_zero)
    (fun Z => by rw [exp_logWeight hGp0]; exact retWeight_le_poly hGp0 hGB Z)
    (norm_fderiv_logWeight_le_lin hGp hGK hGp0 hBK)
    (abs_velLap_logWeight_le hGp hGK hGp0)
    (H := fun r => markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
    (rf := fun r => retField ψ ζ a N E r)
    (J := fun r => fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
      (w (tclamp T r)))
    (C := fun r => fluxC ψ ξ a b E (tclamp T r)
      (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
    (Bs := fun r Z => srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
        (w (tclamp T r)) Z +
      srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
      omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
        (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
    (fun r _ => (hH r).1.of_le (by norm_num))
    (fun r _ Z => markedMarginal_nonneg k m (fun _ => h0 _ _) (hw0 _ (tclamp_mem hT0 r)) Z)
    (fun r _ Z => (hH r).2.1 Z) (fun r _ Z => (hH r).2.2.1 Z)
    (fun r _ Z => norm_retField_le hEM hK r Z)
    (fun r _ => integrable_polyWeight_of_lintegral_le (hH r).1.continuous.aestronglyMeasurable
      (le_max_right _ _) ((hH r).2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    (fun r _ => integrable_polyWeight_of_lintegral_le
      ((hH r).1.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (le_max_right _ _) ((hH r).2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    (fun r _ i => (hF r).1 i) (fun r _ i => (hF r).2.1 i) (fun r _ => (hF r).2.2)
    (fun r _ => (hma.of_uncurry_left (x := r)).aestronglyMeasurable) hCχ hχD
    (fun j r _ => ((hmbd j).of_uncurry_left (x := r)).aestronglyMeasurable)
  exact hres

/-- **Residual-free integrated `L^q` identity at level `k`** (`hier_smooth_regularity`, the corresponding source passage):
the conclusion of `lq_integrated_identity_cast` with `int_a`, `bound_a`, `bound_bd` DISCHARGED
(`lqCast_bounds`) and the exhaustion cutoffs constructed (`exists_cutoff_family_fd`,
`‖Dχₙ‖ ≤ C/(n + 1)`). The pair weight `Gp` has a bounded force `‖K_G‖ ≤ B_K` (true of the
source's `G_L`, see `lq_integrated_identity_cast_GL`). -/
theorem lq_integrated_identity_cast_rf [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (hGcont : ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ))
    (hreg : ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ))
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ} (hGB : ∀ x, Gp x ≤ BG)
    {KG : Space → Space} (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) {BK : ℝ}
    (hBK : ∀ x, ‖KG x‖ ≤ BK) {q : ℝ} (hq : 2 ≤ q) :
    IntervalIntegrable (fun r => ∫ x, lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q t x =
        (∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x := by
  obtain ⟨χ, Cχ, hCχ, hχ, hχc, hχ0, hχ1, hχD, hχt⟩ :=
    exists_cutoff_family_fd (X := Fin k → Phase1)
  obtain ⟨hia, hKa, hKb⟩ := lqCast_bounds k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec
    hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB
    hDwB hGp hGp0 hGB hGK hBK hq hχ hχc hχ0 hCχ hχD
  exact lq_integrated_identity_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁
    hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
    hGp hGp0 hGB hq hχ hχc hχ0 hχ1 hχt hia hKa hKb

/-- **Residual-free integrated `L^q` identity for the source weight** `P_k` built on
`G_L = Φ_ζ − Φ_a` (the corresponding source passage, the corresponding source passage, the corresponding source passage), `ζ < a`: `lq_integrated_identity_cast_rf` with the
force bound from `zetaPotential_weight_hyp`, `exists_norm_kLoc_le` and `G_L ≤ B_G` from
`exists_pairPot_le`. -/
theorem lq_integrated_identity_cast_GL [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (hGcont : ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ))
    (hreg : ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ))
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hζa : ζ < a) {q : ℝ} (hq : 2 ≤ q) :
    IntervalIntegrable (fun r => ∫ x, lqACast k m hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q t x =
        (∫ x, lqUCast k m hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x := by
  obtain ⟨hGp, hGK, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨BK, -, hBK⟩ := exists_norm_kLoc_le hψ hζ ha
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  exact lq_integrated_identity_cast_rf k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁
    hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
    hGp hGp0 hGB hGK hBK hq

/-- **`hier_smooth_regularity` with a residual-free conjunct (E)** (the corresponding source passage): conjuncts (A)–(D) as
in `hier_smooth_regularity` (same `Ψ`), and (E) the time-integrated `L^q` identity at every
level-cast weight `P_k = retWeight` whose pair potential has a bounded force, WITHOUT the residual
antecedents `hia`/`hKa`/`hKb` and without any cutoff hypotheses (`lq_integrated_identity_cast_rf`). -/
theorem hier_smooth_regularity_rf [IsProbabilityMeasure P] {k m : ℕ}
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2) ∧
      (∀ s z, 0 ≤ auxDens P G₀ Ψ s z) ∧
      (∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1) ∧
      (∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z) ∧
      ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ) ∧
      (∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) → (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) →
        ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginal k m (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
    (∀ p : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖auxDens P G₀ Ψ t y‖ₑ ≤ ENNReal.ofReal C) ∧
    (∀ (B : ℝ) (p : ℕ), ∃ c₀ c₁ c₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ {w : Phase1 → ℝ}, Measurable w →
      (∀ z, |w z| ≤ B) →
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖markedMarginal k m (auxDens P G₀ Ψ t) w Zk‖ₑ ≤ ENNReal.ofReal c₀) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w) Zk‖ₑ ≤ ENNReal.ofReal c₁) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w)) Zk‖ₑ ≤
              ENNReal.ofReal c₂)) ∧
    (∀ {T₁ : ℝ}, 0 ≤ T₁ → ∀ {f : ℝ → PS (k + m) → ℝ}, HRS.IsC12On T₁ univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T₁, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T₁, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T₁, ∀ y,
        |genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) t y| ≤ C) →
      ∀ {t : ℝ}, t ∈ Icc 0 T₁ →
        ∫ z, auxDens P G₀ Ψ t z * f t z = (∫ z, auxDens P G₀ Ψ 0 z * f 0 z) +
          ∫ s in Icc 0 t, ∫ z, auxDens P G₀ Ψ s z *
            genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s z) ∧
    (∀ {T₁ : ℝ}, 0 < T₁ → ∀ {φ : ℝ → (Fin k → Phase1) → ℝ}, HRS.IsC12On T₁ univ φ →
        ∀ {ρ : ℝ}, (∀ s ∈ Icc 0 T₁, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) →
        ∀ {w : ℝ → Phase1 → ℝ}, HRS.IsC12On T₁ univ w → IsBackwardSol T₁ ν E w → ∀ {B : ℝ},
        (∀ s ∈ Icc 0 T₁, ∀ z, |w s z| ≤ B) → (∀ s ∈ Icc 0 T₁, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) →
        ∀ {t : ℝ}, t ∈ Icc 0 T₁ →
        ∫ Z, φ t Z * markedMarginal k m (auxDens P G₀ Ψ t) (w t) Z =
          (∫ Z, φ 0 Z * markedMarginal k m (auxDens P G₀ Ψ 0) (w 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T₁ ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (auxDens P G₀ Ψ s) (w s) Z) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (auxDens P G₀ Ψ s) (w s) Z i))) +
                (∫ Z, φ s Z * srcS1 ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z) +
                (∫ Z, φ s Z * srcS2 ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z) +
                ∫ Z, φ s Z * omSource (auxDens P G₀ Ψ s) (w s)
                  (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z)) ∧
    (∀ {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ} (hGB : ∀ x, Gp x ≤ BG)
    {KG : Space → Space} (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) {BK : ℝ}
    (hBK : ∀ x, ‖KG x‖ ≤ BK) {q : ℝ} (hq : 2 ≤ q),
    IntervalIntegrable (fun r => ∫ x, lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q t x =
        (∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) := by
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg, hB1, hB2, hC, hD, -⟩ :=
    hier_smooth_regularity hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hν hY₀ hY hG₀
      hG₀s hG₀0 hlaw hG₀σ hT
  refine ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg, hB1, hB2, hC, hD, ?_⟩
  intro w hw hbw hw0 B hwB hDwB Gp hGp hGp0 BG hGB KG hGK BK hBK q hq
  exact lq_integrated_identity_cast_rf k m rfl hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁
    hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
    hGp hGp0 hGB hGK hBK hq

end Concrete

end TerminalFieldCoulomb.Hierarchy
