module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveI
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm

/-!
# prop:gradient, node G6e/f (part 12): the removal rate `tPair_removal_rate_zd` (G6-T)

Author B. Sum of the integrated removal terms `rem_term_pi` over the ordered pairs of disjoint pairs, in the `zdMap del Zfix` form consumed by
E's `tasm_sq_le` (`hR` premise of `integral_sq_sum_le`). Source l.2552-2594: the removal error is
`C 𝒜² h H/(N r) + C 𝒜² (h H/(N r)) Wn b⁻² P(bad) / r^{2d}`; the constants do not depend on `N, H, M, t, b, keep, src, del, Zfix, Pr, r, h, ξ, u₀`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

theorem pairSet_eq_pair_B {ι : Type*} [DecidableEq ι] (p : ι × ι) : pairSet p = {p.1, p.2} :=
  Finset.ext fun a => by rw [mem_pairSet]; simp

/-- `|∫ a b| ≤ B` from a bound of the lintegral of the absolute values. -/
theorem abs_integral_mul_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ x, ENNReal.ofReal |a x| * ENNReal.ofReal |b x| ∂μ ≤ ENNReal.ofReal B) :
    |∫ x, a x * b x ∂μ| ≤ B := by
  have h1 := norm_integral_le_lintegral_norm (μ := μ) (fun x => a x * b x)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : ∫⁻ x, ENNReal.ofReal ‖a x * b x‖ ∂μ = ∫⁻ x, ENNReal.ofReal |a x| * ENNReal.ofReal |b x| ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [h2]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- The two removal integrals of a pair of disjoint pairs, from the two integrated bounds. -/
theorem removal_pair_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} [DecidableEq ι]
    (g : Finset ι → ι → ι → Ω → ℝ) (src : Finset ι) (p q : ι × ι) (Tb : ℝ) (hTb : 0 ≤ Tb)
    (h1 : ∫⁻ Y, ENNReal.ofReal |g src p.1 p.2 Y - g (src \ {q.1, q.2}) p.1 p.2 Y| *
      ENNReal.ofReal |g src q.1 q.2 Y| ∂μ ≤ ENNReal.ofReal Tb)
    (h2 : ∫⁻ Y, ENNReal.ofReal |g src q.1 q.2 Y - g (src \ {p.1, p.2}) q.1 q.2 Y| *
      ENNReal.ofReal |g (src \ {q.1, q.2}) p.1 p.2 Y| ∂μ ≤ ENNReal.ofReal Tb) :
    |∫ Y, (g src p.1 p.2 Y - g (src \ pairSet q) p.1 p.2 Y) * g src q.1 q.2 Y ∂μ| +
      |∫ Y, g (src \ pairSet q) p.1 p.2 Y * (g src q.1 q.2 Y - g (src \ pairSet p) q.1 q.2 Y) ∂μ| ≤ 2 * Tb := by
  rw [pairSet_eq_pair_B p, pairSet_eq_pair_B q]
  have e1 := abs_integral_mul_le_of_lintegral (μ := μ)
    (a := fun Y => g src p.1 p.2 Y - g (src \ {q.1, q.2}) p.1 p.2 Y) (b := fun Y => g src q.1 q.2 Y) hTb h1
  have e2 := abs_integral_mul_le_of_lintegral (μ := μ)
    (a := fun Y => g src q.1 q.2 Y - g (src \ {p.1, p.2}) q.1 q.2 Y)
    (b := fun Y => g (src \ {q.1, q.2}) p.1 p.2 Y) hTb h2
  have e3 : ∫ Y, g (src \ {q.1, q.2}) p.1 p.2 Y * (g src q.1 q.2 Y - g (src \ {p.1, p.2}) q.1 q.2 Y) ∂μ =
      ∫ Y, (g src q.1 q.2 Y - g (src \ {p.1, p.2}) q.1 q.2 Y) * g (src \ {q.1, q.2}) p.1 p.2 Y ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    exact mul_comm _ _
  rw [e3]
  linarith

/-- `(N-1)⁻¹ N ≤ 2` for `N ≥ 2`. -/
theorem inv_sub_one_mul_le_two {N : ℝ} (hN : 2 ≤ N) : (N - 1)⁻¹ * N ≤ 2 := by
  have h1 : 0 < N - 1 := by linarith
  rw [inv_mul_eq_div, div_le_iff₀ h1]
  linarith

/-- `D = N r^d r^{-(1+s)} ≤ 𝒜` (as in `rate_D_le_Acal`). -/
theorem rem_D_le_Acal {s e : ℝ} (hαs : 1 + s ≤ alpha d e) {N r : ℝ} (hN : 0 ≤ N) (hr : 0 < r) (hr1 : r ≤ 1) :
    N * r ^ d * r ^ (-(1 + s)) ≤ Acal d e N r := by
  unfold Acal rho
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hN

/-- The rate algebra: `2 N⁴ C₀ (N-1)⁻³ X⁴ h⁻² r^{-(3+2s)} (R² + W) ≤ 16 C₀ 𝒜² (hH/(Nr)) (1 + W/R²)`. -/
theorem rem_rate_algebra {N r R rho2 hH X4 E Ac C0 W : ℝ} (hN : 2 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hrho2 : 0 < rho2) (hHn : 0 ≤ hH) (hX4 : X4 ≤ hH) (hX40 : 0 ≤ X4) (hE : E * N ≤ 2) (hE0 : 0 ≤ E)
    (hAc : N * R * rho2 ≤ Ac) (hC0 : 0 ≤ C0) (hW : 0 ≤ W) :
    2 * N ^ 4 * (C0 * E ^ 3 * X4 * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) ≤
      16 * C0 * Ac ^ 2 * (hH / (N * r)) + 16 * C0 * Ac ^ 2 * ((hH / (N * r)) * W / R ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hrne : r ≠ 0 := hr.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hfac : N ^ 4 * E ^ 3 ≤ 8 * N := by
    have h1 : E ^ 3 * N ^ 3 ≤ 8 := by
      have h5 := pow_le_pow_left₀ (mul_nonneg hE0 hN0.le) hE 3
      calc E ^ 3 * N ^ 3 = (E * N) ^ 3 := by ring
        _ ≤ 2 ^ 3 := h5
        _ = 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 hN0.le]
  have hS : 0 ≤ rho2 ^ 2 * r⁻¹ * (R ^ 2 + W) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hrinv) (add_nonneg (sq_nonneg _) hW)
  have step1 : 2 * N ^ 4 * (C0 * E ^ 3 * X4 * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) ≤
      2 * (8 * N) * (C0 * hH * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) := by
    have hA : N ^ 4 * E ^ 3 * X4 ≤ 8 * N * hH := by
      calc N ^ 4 * E ^ 3 * X4 ≤ 8 * N * X4 := mul_le_mul_of_nonneg_right hfac hX40
        _ ≤ 8 * N * hH := mul_le_mul_of_nonneg_left hX4 (by linarith)
    have hB : 0 ≤ C0 * (rho2 ^ 2 * r⁻¹ * (R ^ 2 + W)) := mul_nonneg hC0 hS
    calc 2 * N ^ 4 * (C0 * E ^ 3 * X4 * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) =
          2 * ((N ^ 4 * E ^ 3 * X4) * (C0 * (rho2 ^ 2 * r⁻¹ * (R ^ 2 + W)))) := by ring
      _ ≤ 2 * ((8 * N * hH) * (C0 * (rho2 ^ 2 * r⁻¹ * (R ^ 2 + W)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hB) (by norm_num)
      _ = 2 * (8 * N) * (C0 * hH * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) := by ring
  have step2 : 2 * (8 * N) * (C0 * hH * (rho2 ^ 2 * r⁻¹) * (R ^ 2 + W)) =
      16 * C0 * (N * R * rho2) ^ 2 * (hH / (N * r)) +
        16 * C0 * (N * R * rho2) ^ 2 * ((hH / (N * r)) * W / R ^ 2) := by
    field_simp
    ring
  have hAc0 : 0 ≤ N * R * rho2 := (mul_pos (mul_pos hN0 hR) hrho2).le
  have step3 : (N * R * rho2) ^ 2 ≤ Ac ^ 2 := pow_le_pow_left₀ hAc0 hAc 2
  have hq0 : 0 ≤ hH / (N * r) := div_nonneg hHn (mul_pos hN0 hr).le
  have hq1 : 0 ≤ (hH / (N * r)) * W / R ^ 2 := div_nonneg (mul_nonneg hq0 hW) (sq_nonneg _)
  have h16 : 0 ≤ 16 * C0 := mul_nonneg (by norm_num) hC0
  refine step1.trans (le_of_eq step2 |>.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step3 h16) hq0)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step3 h16) hq1)

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6-T (removal rate, `Zdel` form; source l.2552-2594).** -/
theorem tPair_removal_rate_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), (src \ keep).card ≤ 6 →
      ∀ del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → ∀ Zfix : Config d N,
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Y, (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 -
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2) *
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2 *
              (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 -
                tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet p) ξ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N|) ≤
        C * Acal d e N r ^ 2 * (h * H / (N * r)) +
          C * Acal d e N r ^ 2 * ((h * H / (N * r)) *
            ((1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e)) *
              (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal)) / (r ^ d) ^ 2) := by
  obtain ⟨C₀', hC₀', N₀, hterm⟩ :=
    rem_term_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  refine ⟨16 * C₀', by positivity, N₀, fun N hN H M hR t ht b hb keep src hsrc del hkd Zfix Pr hPr r hrp hr1 h hh
    ξ hξm hξ u₀ hu₀ hu₀t htuh => ?_⟩
  have hM : 0 < M := shiftRegime_M_pos hR
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hH0 : 0 < H := hM.trans_le hMH
  have hN2' : 2 ≤ N := by exact_mod_cast hN2
  have hX0 : 0 ≤ t - u₀ := by linarith
  have hXH : t - u₀ ≤ H := by
    have := le_max_left (t - H) 0
    linarith
  have hprob : IsProbabilityMeasure (densAtN f t N) := by
    have := isProbabilityMeasure_densAt hf₀ hsol ht
    unfold densAtN; infer_instance
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μk := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμk
  set β : ℝ := b⁻¹ ^ 2 * μk.toReal with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  set Wn : ℝ := 1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e) with hWn
  have hWn0 : 0 ≤ Wn := by
    have : 0 ≤ max K₀ 0 / Real.log 2 * Real.log N := mul_nonneg (div_nonneg (le_max_right _ _) hl2.le) hlogN
    have h2 : 0 ≤ M ^ (-alpha d e) := Real.rpow_nonneg hM.le _
    rw [hWn]
    positivity
  set E : ℝ := ((N : ℝ) - 1)⁻¹ with hE
  have hE0 : 0 ≤ E := inv_nonneg.2 (by linarith)
  have hRr : 0 < r ^ d := pow_pos hrp d
  have hrho2 : 0 < r ^ (-(1 + s)) := Real.rpow_pos_of_pos hrp _
  set Tb : ℝ := C₀' * E ^ 3 * (t - u₀) ^ 4 * (h⁻¹) ^ 2 * r ^ (-(3 + 2 * s)) * ((r ^ d) ^ 2 + Wn * β) with hTb
  have hrr0 : 0 ≤ r ^ (-(3 + 2 * s)) := Real.rpow_nonneg hrp.le _
  have hTb0 : 0 ≤ Tb := by
    rw [hTb]
    have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
    positivity
  -- one disjoint pair of pairs
  have hpair : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) →
      |∫ Y, (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 -
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2) *
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2 *
              (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 -
                tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet p) ξ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N| ≤ 2 * Tb := by
    intro p hp q hq hpq
    obtain ⟨hp12, hp1, hp2⟩ := hPr p hp
    obtain ⟨hq12, hq1, hq2⟩ := hPr q hq
    set ext : Finset (Fin N) := keep \ (pairSet p ∪ pairSet q) with hext
    have hpq' : ∀ a ∈ pairSet p, ∀ b' ∈ pairSet q, a ≠ b' := fun a ha b' hb' hab =>
      Finset.disjoint_left.1 hpq ha (hab ▸ hb')
    have hP1 : p.1 ∈ pairSet p := mem_pairSet.2 (Or.inl rfl)
    have hP2 : p.2 ∈ pairSet p := mem_pairSet.2 (Or.inr rfl)
    have hQ1 : q.1 ∈ pairSet q := mem_pairSet.2 (Or.inl rfl)
    have hQ2 : q.2 ∈ pairSet q := mem_pairSet.2 (Or.inr rfl)
    have hik : p.1 ≠ q.1 := hpq' _ hP1 _ hQ1
    have hil : p.1 ≠ q.2 := hpq' _ hP1 _ hQ2
    have hjk : p.2 ≠ q.1 := hpq' _ hP2 _ hQ1
    have hjl : p.2 ≠ q.2 := hpq' _ hP2 _ hQ2
    have hnE : ∀ a ∈ pairSet p ∪ pairSet q, a ∉ ext := fun a ha hae => (Finset.mem_sdiff.1 hae).2 ha
    have hp1E : p.1 ∉ ext := hnE _ (Finset.mem_union_left _ hP1)
    have hp2E : p.2 ∉ ext := hnE _ (Finset.mem_union_left _ hP2)
    have hq1E : q.1 ∉ ext := hnE _ (Finset.mem_union_right _ hQ1)
    have hq2E : q.2 ∉ ext := hnE _ (Finset.mem_union_right _ hQ2)
    have hedel : ∀ k ∈ ext, k ∉ del := fun k hk => hkd k (Finset.mem_sdiff.1 hk).1
    have hcard : (src \ ext).card ≤ 10 := by
      have hsub : src \ ext ⊆ (src \ keep) ∪ (pairSet p ∪ pairSet q) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        by_cases hxk : x ∈ keep
        · refine Finset.mem_union_right _ ?_
          by_contra hxU
          exact hx.2 (Finset.mem_sdiff.2 ⟨hxk, hxU⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxk⟩)
      calc (src \ ext).card ≤ ((src \ keep) ∪ (pairSet p ∪ pairSet q)).card := Finset.card_le_card hsub
        _ ≤ (src \ keep).card + (pairSet p ∪ pairSet q).card := Finset.card_union_le _ _
        _ ≤ 6 + 4 := by
          refine add_le_add hsrc ?_
          exact (Finset.card_union_le _ _).trans (add_le_add (card_pairSet_le p) (card_pairSet_le q))
        _ = 10 := by norm_num
    have hcard2 : ∀ S : Finset (Fin N), ((src \ S) \ ext).card ≤ 10 := fun S =>
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl _))).trans hcard
    have hbad : (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal ≤ μk.toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      intro Y hY hgood
      exact hY (goodEvent_mono hN2' hH0.le hM ht.1 Finset.sdiff_subset hgood)
    have hbound : ENNReal.ofReal (C₀' * E ^ 3 * (t - u₀) ^ 4 * (h⁻¹) ^ 2 * r ^ (-(3 + 2 * s)) *
          ((r ^ d) ^ 2 + Wn * (b⁻¹ ^ 2 *
            (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal))) ≤ ENNReal.ofReal Tb := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
      have hb2 : 0 ≤ b⁻¹ ^ 2 := sq_nonneg _
      have h1 : Wn * (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal) ≤ Wn * β :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad hb2) hWn0
      have hP : 0 ≤ C₀' * E ^ 3 * (t - u₀) ^ 4 * (h⁻¹) ^ 2 * r ^ (-(3 + 2 * s)) := by positivity
      rw [hTb]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hP
    have h1 := hterm N hN H M hR t ht b hb ext del hedel Zfix p.1 p.2 q.1 q.2 hp12 hq12 hik hil hjk hjl hp1E hp2E
      hq1E hq2E (hkd _ hp1) (hkd _ hp2) (hkd _ hq1) (hkd _ hq2) src src hcard hcard r hrp hr1
      h hh ξ hξm hξ u₀ hu₀ hu₀t
    have h2 := hterm N hN H M hR t ht b hb ext del hedel Zfix q.1 q.2 p.1 p.2 hq12 hp12 (Ne.symm hik)
      (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) hq1E hq2E hp1E hp2E (hkd _ hq1) (hkd _ hq2) (hkd _ hp1)
      (hkd _ hp2) src (src \ {q.1, q.2}) hcard (hcard2 _) r hrp hr1 h hh ξ hξm hξ u₀ hu₀ hu₀t
    exact removal_pair_abs_le (densAtN f t N)
      (fun S i j Y => tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf S ξ (zdMap del Zfix Y) i j) src p q Tb
      hTb0 (h1.trans hbound) (h2.trans hbound)
  -- sum over the pairs of pairs
  have hcardPr : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Pr.card ≤ N * N := by
      have := Finset.card_le_univ Pr
      simpa [Fintype.card_prod] using this
    have : (Pr.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul] at this
    rw [sq]
    exact this
  have hsum : ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
      (|∫ Y, (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 -
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2) *
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2 *
              (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 -
                tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet p) ξ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N|) ≤ 2 * (N : ℝ) ^ 4 * Tb := by
    calc _ ≤ ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)), 2 * Tb :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            hpair p hp q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2
      _ = ∑ p ∈ Pr, ((Pr.filter (fun q => Disjoint (pairSet p) (pairSet q))).card : ℝ) * (2 * Tb) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Pr, (Pr.card : ℝ) * (2 * Tb) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (mul_nonneg (by norm_num) hTb0)
      _ = (Pr.card : ℝ) * ((Pr.card : ℝ) * (2 * Tb)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (2 * Tb)) := by
          have h0 : 0 ≤ (Pr.card : ℝ) := Nat.cast_nonneg _
          have h2 : (Pr.card : ℝ) * (2 * Tb) ≤ (N : ℝ) ^ 2 * (2 * Tb) :=
            mul_le_mul_of_nonneg_right hcardPr (mul_nonneg (by norm_num) hTb0)
          calc (Pr.card : ℝ) * ((Pr.card : ℝ) * (2 * Tb)) ≤ (Pr.card : ℝ) * ((N : ℝ) ^ 2 * (2 * Tb)) :=
                mul_le_mul_of_nonneg_left h2 h0
            _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (2 * Tb)) :=
                mul_le_mul_of_nonneg_right hcardPr (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hTb0))
      _ = 2 * (N : ℝ) ^ 4 * Tb := by ring
  refine hsum.trans ?_
  -- the rate algebra
  have hEN : E * N ≤ 2 := by
    rw [hE]; exact inv_sub_one_mul_le_two hN2
  have hhH : 0 ≤ h * H := by positivity
  have hX4 : (t - u₀) ^ 4 * (h⁻¹) ^ 2 ≤ h * H := by
    have hXh : (t - u₀) * h⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hh]
      exact htuh
    have hsq : ((t - u₀) * h⁻¹) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (t - u₀) * h⁻¹ := mul_nonneg hX0 (inv_nonneg.2 hh.le)
      nlinarith
    calc (t - u₀) ^ 4 * (h⁻¹) ^ 2 = (t - u₀) ^ 2 * ((t - u₀) * h⁻¹) ^ 2 := by ring
      _ ≤ (t - u₀) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (t - u₀) * (t - u₀) := by ring
      _ ≤ h * H := mul_le_mul htuh hXH hX0 hh.le
  have hrrs : r ^ (-(3 + 2 * s)) = (r ^ (-(1 + s))) ^ 2 * r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, ← Real.rpow_neg_one, ← Real.rpow_add hrp]
    congr 1
    push_cast
    ring
  have hAc := rem_D_le_Acal (d := d) (s := s) (e := e) hαs (N := (N : ℝ)) (by linarith) hrp (by linarith)
  have hX40 : 0 ≤ (t - u₀) ^ 4 * (h⁻¹) ^ 2 := by positivity
  have hfin := rem_rate_algebra (N := (N : ℝ)) (r := r) (R := r ^ d) (rho2 := r ^ (-(1 + s))) (hH := h * H)
    (X4 := (t - u₀) ^ 4 * (h⁻¹) ^ 2) (E := E) (Ac := Acal d e N r) (C0 := C₀') (W := Wn * β) hN2 hrp hRr hrho2
    hhH hX4 hX40 hEN hE0 hAc hC₀' (mul_nonneg hWn0 hβ0)
  have hTbeq : 2 * (N : ℝ) ^ 4 * Tb = 2 * (N : ℝ) ^ 4 * (C₀' * E ^ 3 * ((t - u₀) ^ 4 * (h⁻¹) ^ 2) *
      ((r ^ (-(1 + s))) ^ 2 * r⁻¹) * ((r ^ d) ^ 2 + Wn * β)) := by
    rw [hTb, hrrs]; ring
  rw [hTbeq]
  refine hfin.trans (le_of_eq ?_)
  ring

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
