import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsFix
import TerminalFieldCoulomb.Hierarchy.LqBulkIdentity
import TerminalFieldCoulomb.Hierarchy.BarrierInputs

/-!
# Bridges for the concrete barrier composition (A52(1),(4),(5); the corresponding source passage)

* `lqA'_eq_q_lqRHSDens`: the corrected bulk `a′` at the limit scalar families is `q · lqRHSDens`.
* `FixedChiIdentity.mono`: horizon `T` to `t ≤ T`.
* `levelNormQ_eq_integral_exp_logWeight`, `levelNormQ_eq_integral_clamped`: `hNf` with
  `φ = logWeight` (`e^φ = P_k`) and the time-clamped `u` of `fixedChiIdentity_marked`.
* `nonneg_of_normineq_barB_le`, `barrier_of_fixedChi'`: `hCs0` discharged (A43(d)).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {k : ℕ}

/-- **The corrected bulk integrand is `q · lqRHSDens`** (A50/B1, A52(1); the corresponding source passage, the corresponding source passage): at the
limit scalar families `p₁ = q x^{q−1}`, `p₂ = q(q−1)x^{q−2}`, `pΦ = (q−2)x^q`, with `F = e^φ H ≥ 0`
and `e^φ B = S₁ + S₂ + S₃`, `lqA' = q · lqRHSDens` with `gFᵢ = ∇_{vᵢ}F`, `pφᵢ = ∇_{vᵢ}φ`,
`PJ = e^φ J`, `PC = e^φ C` and the weight bracket `β = Dφ(rf) + ν|∇_Vφ|² − ν(1 − 2/q)Δ_Vφ`. -/
theorem lqA'_eq_q_lqRHSDens {ν q : ℝ} (hq : 2 ≤ q) (φ H : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1) (J C : (Fin k → Phase1) → Fin k → Space)
    (B S1 S2 S3 : (Fin k → Phase1) → ℝ) (Z : Fin k → Phase1) (hF : 0 ≤ expWt φ H Z)
    (hS : Real.exp (φ Z) * B Z = S1 Z + S2 Z + S3 Z) :
    lqA' ν φ H rf J C B (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) Z =
      q * lqRHSDens ν q (expWt φ H) (fun i x => velSlot (fderiv ℝ (expWt φ H) x) i)
        (fun i x => velSlot (fderiv ℝ φ x) i)
        (fun i x => Real.exp (φ x) • J x i) (fun i x => Real.exp (φ x) • C x i)
        (fun x => fderiv ℝ φ x (rf x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c))
        S1 S2 S3 Z := by
  rw [← lqBulk_eq_q_lqRHSDens' hq (expWt φ H) (fun x => Real.exp (φ x)) B S1 S2 S3
    (fun x => fderiv ℝ (expWt φ H) x) (fun x => fderiv ℝ φ x)
    (fun x => fderiv ℝ (fderiv ℝ φ) x) rf J C Z hF hS]
  unfold lqA' lqA
  simp only [mul_assoc ν, Finset.sum_mul]

/-- Restricting a fixed-cutoff identity from horizon `T` to `t ≤ T` (A52(4)). -/
theorem FixedChiIdentity.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} {T t : ℝ}
    {χ : ℕ → X → ℝ} {u a : ℝ → X → ℝ} {bd : ℕ → ℝ → X → ℝ}
    (h : FixedChiIdentity μ T χ u a bd) (htT : t ≤ T) : FixedChiIdentity μ t χ u a bd :=
  fun n s hs => h n s ⟨hs.1, hs.2.trans htT⟩

/-- **`hNf` for the concrete level norm** (A52(4)): with `φ = logWeight` (`e^φ = P_k`),
`N_k = levelNormQ` is the integral of `u = (e^φ H_k)^q`, where `‖·‖^q = (·)^q` for the nonnegative
`P_k H_k`. -/
theorem levelNormQ_eq_integral_exp_logWeight {k m : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x)
    {q : ℝ} {G : Existence.PS (k + m) → ℝ} (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ}
    (hw0 : ∀ z, 0 ≤ w z) :
    levelNormQ (k + m) Gp q G w k =
      ∫ Z, (Real.exp (logWeight (k + m) Gp Z) * markedMarginal k m G w Z) ^ q := by
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 rfl]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  simp only [exp_logWeight hGp0, markedMarginalCast, castPS_rfl]

/-- `hNf` on `[0, t]`, `t ≤ T`, for the time-clamped `u` of `fixedChiIdentity_marked`. -/
theorem levelNormQ_eq_integral_clamped {k m : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x)
    {q T t : ℝ} (htT : t ≤ T) {G : ℝ → Existence.PS (k + m) → ℝ}
    (hG0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ G s z) {w : ℝ → Phase1 → ℝ}
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) :
    ∀ s ∈ Icc 0 t, levelNormQ (k + m) Gp q (G s) (w s) k =
      ∫ Z, (Real.exp (logWeight (k + m) Gp Z) *
        markedMarginal k m (G (tclamp T s)) (w (tclamp T s)) Z) ^ q := by
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  rw [tclamp_eq hsT]
  exact levelNormQ_eq_integral_exp_logWeight hGp0 (hG0 s hsT) (hw0 s hsT)

/-- `0 ≤ C_*` from `C(B + B²) ≤ C_*` (A43(d)/A52(5): `hCs0` is derivable). -/
theorem nonneg_of_normineq_barB_le {Cd CJ CS1 CS2 C0 T Cs : ℝ}
    (hCs : normineq_const Cd CJ CS1 CS2 * (barB C0 (normineq_const Cd CJ CS1 CS2) T +
      barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2) ≤ Cs) : 0 ≤ Cs := by
  have h1 : 0 ≤ normineq_const Cd CJ CS1 CS2 :=
    le_trans (by norm_num) (le_trans (le_max_right _ _ : (2 : ℝ) ≤ max CS2 2)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2 : 0 ≤ barB C0 (normineq_const Cd CJ CS1 CS2) T := by
    unfold barB
    have : 0 ≤ max C0 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  exact le_trans (by positivity) hCs

/-- `barrier_of_fixedChi` without the redundant `hCs0` (A43(d), A52(5)). -/
theorem barrier_of_fixedChi' {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)]
    {q ν t T κ Cs C0 R Cd CJ CS1 CS2 : ℝ} {N : ℕ} {Nf : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {χ : ∀ k, ℕ → X k → ℝ} {u a : ∀ k, ℝ → X k → ℝ}
    {bd : ∀ k, ℕ → ℝ → X k → ℝ}
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s) (hqb : ∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNf : ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s = ∫ x, u k s x ∂μ k)
    (hE : ∀ k ≤ N, ExhaustionData (μ k) t (χ k) (u k) (a k) (bd k))
    (hid : ∀ k ≤ N, FixedChiIdentity (μ k) t (χ k) (u k) (a k) (bd k))
    (hdat : ∀ k ≤ N, ∀ᵐ r, r ∈ Ioc 0 t → 0 < Nf k r →
      LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 (b r) (A1 r) (D r) (∫ x, a k r x ∂μ k)
        (Nf k r ^ (1 / q)) (Nf (k + 1) r ^ (1 / q)) (Nf (k + 2) r ^ (1 / q)))
    (hinit : ∀ k ≤ N, Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R))
    (hsmall : ∀ s ∈ Icc 0 t,
      normineq_const Cd CJ CS1 CS2 * (q / ν) * κ ^ 2 *
          barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2 +
        normineq_const Cd CJ CS1 CS2 * κ * A1 s * barB C0 (normineq_const Cd CJ CS1 CS2) T ≤ 1)
    (hCs : normineq_const Cd CJ CS1 CS2 * (barB C0 (normineq_const Cd CJ CS1 CS2) T +
      barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2) ≤ Cs) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s ^ (1 / q) ≤
      2 * Real.exp (16 * R) * barB C0 (normineq_const Cd CJ CS1 CS2) T ^ k *
        Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (κ + b u)) :=
  barrier_of_fixedChi hq hν hν1 hκ hC0 (nonneg_of_normineq_barB_le hCs) ht htT hDi hb hD0 hb0
    hqb hA0 hnn htop hNf hE hid hdat hinit hsmall hCs

end TerminalFieldCoulomb.Hierarchy
