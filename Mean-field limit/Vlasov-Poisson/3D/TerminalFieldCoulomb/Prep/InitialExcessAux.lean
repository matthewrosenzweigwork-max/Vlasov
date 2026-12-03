import Mathlib
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Auxiliary estimates for `initial_excess` (supporting estimate, the corresponding source passage)

Deterministic estimates on `Space = ℝ³` for a density `ρ̂ ≤ Rho` of total mass `1`:
`∫ g(x - y) ρ̂ ≤ 2π Rho + 1`, `∫ g(x-y)² ρ̂ ≤ 4π Rho + 1`, `∫ (g(x-y) - N)_+ ρ̂ ≤ 2π Rho / N²`
(`g = ‖·‖⁻¹`), and the real-variable Chernoff inequalities.
-/

namespace TerminalFieldCoulomb.Prep

open MeasureTheory Set
open scoped ENNReal
open TerminalFieldCoulomb.Comparison

theorem exp_le_second (t : ℝ) (ht : 0 ≤ t) : Real.exp t ≤ 1 + t + t ^ 2 * Real.exp t / 2 := by
  set g : ℝ → ℝ := fun t => 1 + t + t ^ 2 * Real.exp t / 2 - Real.exp t with hgdef
  have hd : ∀ x : ℝ, HasDerivAt g (1 + (2 * x * Real.exp x + x ^ 2 * Real.exp x) / 2 - Real.exp x) x := by
    intro x
    have h1 := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_exp x)).div_const 2)).sub (Real.hasDerivAt_exp x)
    convert h1 using 1
    · funext y; simp [hgdef]
    · simp
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 0 < x := by simpa using hx
    rw [(hd x).deriv]
    have h1 : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp x * (x - 1) + 1 ≥ 0 := by
      nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]
    nlinarith [Real.exp_pos x, sq_nonneg x, mul_nonneg (sq_nonneg x) (Real.exp_pos x).le]
  have := hg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp [g] at this
  linarith

/-- `exp t ≤ 1 + t + t² e^T / 2` for `0 ≤ t ≤ T`. -/
theorem exp_le_second' {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t ≤ 1 + t + t ^ 2 * Real.exp T / 2 := by
  have h := exp_le_second t ht
  have : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 htT
  nlinarith [sq_nonneg t]

/-- `(log N)² ≤ 16 √N`. -/
theorem log_sq_le (N : ℝ) (hN : 1 ≤ N) : Real.log N ^ 2 ≤ 16 * Real.sqrt N := by
  have h0 : 0 < N := by linarith
  have h1 : Real.log N ≤ N ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div h0.le (by norm_num)
  have h2 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h3 : (N ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.sqrt_eq_rpow]; norm_num
  calc Real.log N ^ 2 ≤ (N ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = 16 * (N ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 16 * Real.sqrt N := by rw [h3]

section Kernel

theorem measurable_localMajorant (a p : ℝ) : Measurable (localMajorant a p) :=
  (measurable_id.pow_const _).indicator measurableSet_Ioo

/-- `∫ maj_{a,p}(x - y) ρ̂(y) dy ≤ Rho · 4π a^{3-2p}/(3-2p)` for a density `ρ̂ ≤ Rho`. -/
theorem lintegral_majorant_density {a p : ℝ} (ha : 0 < a) (hp : p < 3 / 2) (x : Space)
    (rho : Space → ℝ≥0∞) (Rho : ℝ≥0∞) (hrho : ∀ y, rho y ≤ Rho) :
    ∫⁻ y, ENNReal.ofReal (localMajorant a p ‖x - y‖) * rho y ≤
      Rho * ENNReal.ofReal (4 * Real.pi * (a ^ (3 - 2 * p) / (3 - 2 * p))) := by
  calc ∫⁻ y, ENNReal.ofReal (localMajorant a p ‖x - y‖) * rho y
      ≤ ∫⁻ y, ENNReal.ofReal (localMajorant a p ‖x - y‖) * Rho :=
        lintegral_mono fun y => mul_le_mul' le_rfl (hrho y)
    _ = (∫⁻ y, ENNReal.ofReal (localMajorant a p ‖x - y‖)) * Rho := by
        have hm : Measurable fun y : Space => ENNReal.ofReal (localMajorant a p ‖x - y‖) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_localMajorant a p).comp (measurable_const.sub measurable_id).norm)
        exact lintegral_mul_const _ hm
    _ = _ := by
        rw [lintegral_sub_left_eq_self (fun y : Space => ENNReal.ofReal (localMajorant a p ‖y‖)) x,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_localMajorant hp)
            (Filter.Eventually.of_forall fun x => localMajorant_nonneg _ _ _),
          integral_localMajorant ha hp, mul_comm]

theorem maj_half (r : ℝ) (hr : 0 < r) (a : ℝ) (h : r < a) : localMajorant a (1 / 2) r = r⁻¹ := by
  unfold localMajorant
  rw [Set.indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr, h⟩)]
  have : -2 * (1 / 2 : ℝ) = -1 := by norm_num
  simp only [this, Real.rpow_neg_one]

theorem maj_one (r : ℝ) (hr : 0 < r) (a : ℝ) (h : r < a) : localMajorant a 1 r = (r ^ 2)⁻¹ := by
  unfold localMajorant
  rw [Set.indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr, h⟩)]
  have : -2 * (1 : ℝ) = -(2 : ℕ) := by norm_num
  simp only [this, Real.rpow_neg hr.le, Real.rpow_natCast]

theorem inv_le_maj_add_one (z : Space) :
    ‖z‖⁻¹ ≤ localMajorant 1 (1 / 2) ‖z‖ + 1 := by
  have h0 := localMajorant_nonneg 1 (1 / 2) ‖z‖
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [← h] at h0 ⊢; simp; linarith
  · by_cases h1 : ‖z‖ < 1
    · rw [maj_half _ h 1 h1]; linarith
    · have : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.mp h1)
      linarith

theorem inv_sq_le_maj_add_one (z : Space) :
    (‖z‖⁻¹) ^ 2 ≤ localMajorant 1 1 ‖z‖ + 1 := by
  have h0 := localMajorant_nonneg 1 1 ‖z‖
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [← h] at h0 ⊢; simp; linarith
  · by_cases h1 : ‖z‖ < 1
    · rw [maj_one _ h 1 h1, inv_pow]; linarith
    · have : (‖z‖⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (not_lt.mp h1))
      linarith

theorem tail_le_maj {N : ℝ} (hN : 0 < N) (z : Space) :
    max (‖z‖⁻¹ - N) 0 ≤ localMajorant (1 / N) (1 / 2) ‖z‖ := by
  have h0 := localMajorant_nonneg (1 / N) (1 / 2) ‖z‖
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [← h] at h0 ⊢; simp only [inv_zero, zero_sub]; exact max_le (by linarith) h0
  · by_cases h1 : ‖z‖ < 1 / N
    · rw [maj_half _ h _ h1]
      exact max_le (by linarith [inv_pos.2 h]) (inv_pos.2 h).le
    · have : ‖z‖⁻¹ ≤ N := by
        rw [inv_le_comm₀ h hN]; exact (not_lt.mp h1).trans_eq' (by simp)
      exact max_le (by linarith) h0

section Density

variable (rho : Space → ℝ≥0∞) (Rho : ℝ≥0∞) (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho)
  (hmass : ∫⁻ y, rho y = 1)
include hrhom hrho hmass

theorem lintegral_inv_density (x : Space) :
    ∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * rho y ≤ Rho * ENNReal.ofReal (2 * Real.pi) + 1 := by
  have hm : Measurable fun y : Space => ENNReal.ofReal (localMajorant 1 (1 / 2) ‖x - y‖) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_localMajorant 1 (1 / 2)).comp (measurable_const.sub measurable_id).norm)
  calc ∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * rho y
      ≤ ∫⁻ y, (ENNReal.ofReal (localMajorant 1 (1 / 2) ‖x - y‖) * rho y + rho y) := by
        refine lintegral_mono fun y => ?_
        rw [← add_one_mul, mul_comm, mul_comm (ENNReal.ofReal _ + 1)]
        refine mul_le_mul' le_rfl ?_
        calc ENNReal.ofReal ‖x - y‖⁻¹
            ≤ ENNReal.ofReal (localMajorant 1 (1 / 2) ‖x - y‖ + 1) :=
              ENNReal.ofReal_le_ofReal (inv_le_maj_add_one _)
          _ = _ := by rw [ENNReal.ofReal_add (localMajorant_nonneg _ _ _) zero_le_one]; simp
    _ = (∫⁻ y, ENNReal.ofReal (localMajorant 1 (1 / 2) ‖x - y‖) * rho y) + ∫⁻ y, rho y :=
        lintegral_add_right (fun y => ENNReal.ofReal (localMajorant 1 (1 / 2) ‖x - y‖) * rho y) hrhom
    _ ≤ Rho * ENNReal.ofReal (4 * Real.pi * ((1 : ℝ) ^ (3 - 2 * (1 / 2 : ℝ)) / (3 - 2 * (1 / 2 : ℝ)))) + 1 := by
        rw [hmass]
        exact add_le_add (lintegral_majorant_density (p := 1 / 2) one_pos (by norm_num) x rho Rho hrho) le_rfl
    _ = _ := by
        have e : 4 * Real.pi * ((1 : ℝ) ^ (3 - 2 * (1 / 2 : ℝ)) / (3 - 2 * (1 / 2 : ℝ))) = 2 * Real.pi := by
          norm_num [Real.one_rpow]; ring
        rw [e]

theorem lintegral_inv_sq_density (x : Space) :
    ∫⁻ y, ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) * rho y ≤ Rho * ENNReal.ofReal (4 * Real.pi) + 1 := by
  calc ∫⁻ y, ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) * rho y
      ≤ ∫⁻ y, (ENNReal.ofReal (localMajorant 1 1 ‖x - y‖) * rho y + rho y) := by
        refine lintegral_mono fun y => ?_
        rw [← add_one_mul, mul_comm, mul_comm (ENNReal.ofReal _ + 1)]
        refine mul_le_mul' le_rfl ?_
        calc ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2)
            ≤ ENNReal.ofReal (localMajorant 1 1 ‖x - y‖ + 1) :=
              ENNReal.ofReal_le_ofReal (inv_sq_le_maj_add_one _)
          _ = _ := by rw [ENNReal.ofReal_add (localMajorant_nonneg _ _ _) zero_le_one]; simp
    _ = (∫⁻ y, ENNReal.ofReal (localMajorant 1 1 ‖x - y‖) * rho y) + ∫⁻ y, rho y :=
        lintegral_add_right (fun y => ENNReal.ofReal (localMajorant 1 1 ‖x - y‖) * rho y) hrhom
    _ ≤ Rho * ENNReal.ofReal (4 * Real.pi * ((1 : ℝ) ^ (3 - 2 * (1 : ℝ)) / (3 - 2 * (1 : ℝ)))) + 1 := by
        rw [hmass]
        exact add_le_add (lintegral_majorant_density (p := 1) one_pos (by norm_num) x rho Rho hrho) le_rfl
    _ = _ := by
        have e : 4 * Real.pi * ((1 : ℝ) ^ (3 - 2 * (1 : ℝ)) / (3 - 2 * (1 : ℝ))) = 4 * Real.pi := by
          norm_num [Real.one_rpow]
        rw [e]

theorem lintegral_tail_density {N : ℝ} (hN : 0 < N) (x : Space) :
    ∫⁻ y, ENNReal.ofReal (max (‖x - y‖⁻¹ - N) 0) * rho y ≤
      Rho * ENNReal.ofReal (2 * Real.pi * (1 / N) ^ 2) := by
  calc ∫⁻ y, ENNReal.ofReal (max (‖x - y‖⁻¹ - N) 0) * rho y
      ≤ ∫⁻ y, ENNReal.ofReal (localMajorant (1 / N) (1 / 2) ‖x - y‖) * rho y :=
        lintegral_mono fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (tail_le_maj hN _)) le_rfl
    _ ≤ Rho * ENNReal.ofReal (4 * Real.pi * ((1 / N) ^ (3 - 2 * (1 / 2 : ℝ)) / (3 - 2 * (1 / 2 : ℝ)))) :=
        lintegral_majorant_density (p := 1 / 2) (by positivity) (by norm_num) x rho Rho hrho
    _ = _ := by
        have : (3 - 2 * (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
        have e : 4 * Real.pi * ((1 / N) ^ (3 - 2 * (1 / 2 : ℝ)) / (3 - 2 * (1 / 2 : ℝ))) =
            2 * Real.pi * (1 / N) ^ 2 := by
          rw [this, Real.rpow_natCast]; norm_num; ring
        rw [e]

end Density

end Kernel

section Indep

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditioning on one of two independent variables (Tonelli for `ℝ≥0∞`-valued functions). -/
theorem lintegral_indep_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {A : Ω → α}
    {B : Ω → β} (hA : Measurable A) (hB : Measurable B) (hind : IndepFun A B P)
    (H : α → β → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω, H (A ω) (B ω) ∂P = ∫⁻ x, ∫⁻ ω, H x (B ω) ∂P ∂(P.map A) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hind
  have hAB : Measurable fun ω => (A ω, B ω) := hA.prodMk hB
  have h1 : ∫⁻ ω, H (A ω) (B ω) ∂P = ∫⁻ p, H p.1 p.2 ∂(P.map fun ω => (A ω, B ω)) := by
    rw [lintegral_map (f := fun p : α × β => H p.1 p.2) hH hAB]
  rw [h1, hmap, lintegral_prod (fun p : α × β => H p.1 p.2) hH.aemeasurable]
  congr 1
  funext x
  exact lintegral_map (f := fun y : β => H x y) (hH.comp measurable_prodMk_left) hB

/-- Product structure with one common conditioning variable `X i`:
`E ∏_{j≠i} κ(X_i, X_j) = ∫ dμ(x) ∏_{j≠i} E κ(x, X_j)`. -/
theorem lintegral_cond_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    {X : ι → Ω → α} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (i : ι)
    (κ : α → α → ℝ≥0∞) (hκ : Measurable (Function.uncurry κ)) :
    ∫⁻ ω, ∏ j ∈ Finset.univ.erase i, κ (X i ω) (X j ω) ∂P =
      ∫⁻ x, ∏ j ∈ Finset.univ.erase i, (∫⁻ ω, κ x (X j ω) ∂P) ∂(P.map (X i)) := by
  set T : Finset ι := Finset.univ.erase i with hT
  have hdisj : Disjoint ({i} : Finset ι) T := by simp [hT]
  have h1 := hind.indepFun_finset {i} T hdisj hX
  have hA : IndepFun (X i) (fun ω (j : T) => X j ω) P := by
    have hφ : Measurable (fun a : ({i} : Finset ι) → α => a ⟨i, Finset.mem_singleton_self i⟩) :=
      measurable_pi_apply _
    have := h1.comp (φ := fun a : ({i} : Finset ι) → α => a ⟨i, Finset.mem_singleton_self i⟩)
      (ψ := id) hφ measurable_id
    simpa [Function.comp_def] using this
  have hB : Measurable fun ω (j : T) => X j ω := measurable_pi_iff.2 fun j => hX j
  have hH : Measurable (Function.uncurry fun (x : α) (b : T → α) => ∏ j : T, κ x (b j)) := by
    refine Finset.measurable_prod _ fun j _ => ?_
    exact hκ.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have := lintegral_indep_pair (hX i) hB hA (fun x b => ∏ j : T, κ x (b j)) hH
  have e1 : ∀ ω, ∏ x : T, κ (X i ω) (X (↑x) ω) = ∏ j ∈ T, κ (X i ω) (X j ω) := fun ω =>
    Finset.prod_coe_sort T (fun j => κ (X i ω) (X j ω))
  have e2 : ∀ (x : α) ω, ∏ y : T, κ x (X (↑y) ω) = ∏ j ∈ T, κ x (X j ω) := fun x ω =>
    Finset.prod_coe_sort T (fun j => κ x (X j ω))
  simp_rw [e1, e2] at this
  rw [this]
  congr 1
  funext x
  have hind' : iIndepFun (fun j ω => κ x (X j ω)) P :=
    hind.comp (fun j y => κ x y) (fun j => hκ.comp measurable_prodMk_left)
  exact lintegral_prod_eq_prod_lintegral_of_indepFun T (fun j ω => κ x (X j ω)) hind'
    (fun j => (hκ.comp measurable_prodMk_left).comp (hX j))

end Indep

end TerminalFieldCoulomb.Prep
