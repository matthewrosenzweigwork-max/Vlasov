module

public import KineticRiesz.LaneG.FailureSmoothKL
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# th:failure (iv), node Fiv1: Jensen bounds and the partition count (lane F)

Source: sec:jointentropy, l.6429-6475:
* "By Jensen's inequality on the union, `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N}) ≤ log M + N log(1/b_N)`";
* "`M_N = N!/(n!(m!)^n)`, `log M_N = (m-1)/m N log N + O(N)`";
* "`= d(m-1)n/s log N - log M_N + o(N log N) = (m-1)/m (d/s - 1) N log N + o(N log N)`".

Generic layer, stated relative to the reference law `ν` (a probability measure):
* `klDiv_withDensity_le_log`: a relative density `0 ≤ h ≤ K` gives `KL ≤ log K` (upper Jensen bound;
  in the application `K = M / b_N^N`);
* `neg_log_le_klDiv_withDensity`: if the law lives on `S`, then `KL ≥ -log ν(S)` (lower Jensen
  bound; in the application `ν(S) ≤ ‖f°‖∞^N V`);
* `logPartCount m n = log (mn)! - log n! - n log m!` (`= log M_N`) and
  `abs_logPartCount_sub_le`: `|log M_N - (m-1)/m N log N| ≤ (1 + log m) N`;
* `abs_entropy_rate_pos_sub_le`: the `s > 0` rate identity, up to `(1 + log m) N`.

Provenance: `klDiv_withDensity_ofReal` is G's staged lemma (KineticRiesz.LaneG.FailureSmoothKL,
node F16d), reused unchanged. Stirling's lower bound is Mathlib's `Stirling.le_log_factorial_stirling`.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Real InformationTheory KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

section Jensen

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem integrable_of_integral_one {h : α → ℝ} (h1 : ∫ x, h x ∂ν = 1) : Integrable h ν :=
  Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)

omit [IsProbabilityMeasure ν] in
/-- `ofReal ∫ g ≤ ∫⁻ ofReal g` for integrable `g`. -/
theorem ofReal_integral_le_lintegral {g : α → ℝ} (hgi : Integrable g ν) :
    ENNReal.ofReal (∫ x, g x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- Upper Jensen bound: a relative density bounded by `K` has relative entropy at most `log K`. -/
theorem klDiv_withDensity_le_log {h : α → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) {K : ℝ}
    (hK : ∀ x, h x ≤ K) (h1 : ∫ x, h x ∂ν = 1) :
    klDiv (ν.withDensity fun x => ENNReal.ofReal (h x)) ν ≤ ENNReal.ofReal (log K) := by
  have hi : Integrable h ν := integrable_of_integral_one h1
  have : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  rw [klDiv_withDensity_ofReal ν hm h0]
  have hpt : ∀ x, klFun (h x) ≤ h x * log K + 1 - h x := fun x => by
    rw [klFun_apply]
    have : h x * log (h x) ≤ h x * log K := by
      rcases (h0 x).eq_or_lt with hx | hx
      · rw [← hx]; simp
      · exact mul_le_mul_of_nonneg_left (log_le_log hx (hK x)) (h0 x)
    linarith
  have hA : Integrable (fun x => h x * log K + 1) ν := (hi.mul_const _).add (integrable_const 1)
  have hgi : Integrable (fun x => h x * log K + 1 - h x) ν := hA.sub hi
  have hg0 : 0 ≤ᵐ[ν] fun x => h x * log K + 1 - h x :=
    ae_of_all _ fun x => (klFun_nonneg (h0 x)).trans (hpt x)
  calc ∫⁻ x, ENNReal.ofReal (klFun (h x)) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (h x * log K + 1 - h x) ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, (h x * log K + 1 - h x) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hgi hg0).symm
    _ = ENNReal.ofReal (log K) := by
        rw [integral_sub hA hi, integral_add (hi.mul_const _) (integrable_const 1),
          integral_mul_const, h1]
        simp

/-- Lower Jensen bound: a law living on `S` has relative entropy at least `-log ν(S)`. -/
theorem neg_log_le_klDiv_withDensity {h : α → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (h1 : ∫ x, h x ∂ν = 1) {S : Set α} (hS : MeasurableSet S) (hoff : ∀ x ∉ S, h x = 0)
    (hpos : 0 < ν.real S) :
    ENNReal.ofReal (-log (ν.real S)) ≤ klDiv (ν.withDensity fun x => ENNReal.ofReal (h x)) ν := by
  have hi : Integrable h ν := integrable_of_integral_one h1
  have : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  rw [klDiv_withDensity_ofReal ν hm h0]
  set c : ℝ := (ν.real S)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hpos
  set g : α → ℝ := fun x => h x * log c + 1 - S.indicator (fun _ => c) x with hg
  have hpt : ∀ x, g x ≤ klFun (h x) := fun x => by
    simp only [hg, klFun_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      -- `h log c + h - c ≤ h log h`, from `log y ≤ y - 1` at `y = c / h`
      rcases (h0 x).eq_or_lt with hx0 | hx0
      · rw [← hx0]; simp; linarith
      · have hl := log_le_sub_one_of_pos (div_pos hc0 hx0)
        rw [log_div hc0.ne' hx0.ne'] at hl
        have := mul_le_mul_of_nonneg_left hl hx0.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one] at this
        linarith
    · rw [indicator_of_notMem hx, hoff x hx]; simp
  have hA : Integrable (fun x => h x * log c + 1) ν := (hi.mul_const _).add (integrable_const 1)
  have hB : Integrable (fun x => S.indicator (fun _ => c) x) ν := (integrable_const c).indicator hS
  have hgi : Integrable g ν := hA.sub hB
  calc ENNReal.ofReal (-log (ν.real S)) = ENNReal.ofReal (∫ x, g x ∂ν) := by
        congr 1
        simp only [hg]
        rw [integral_sub hA hB, integral_add (hi.mul_const _) (integrable_const 1), integral_mul_const, h1,
          integral_indicator hS, setIntegral_const]
        rw [integral_const, probReal_univ, one_smul, hc, log_inv, smul_eq_mul,
          mul_inv_cancel₀ hpos.ne']
        ring
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := ofReal_integral_le_lintegral hgi
    _ ≤ ∫⁻ x, ENNReal.ofReal (klFun (h x)) ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)

end Jensen

section Count

/-- `log M_N`, `M_N = (mn)! / (n! (m!)^n)` the number of partitions of `mn` labels into `n`
unordered groups of `m` (source l.6447-6450). -/
@[expose] def logPartCount (m n : ℕ) : ℝ :=
  log ((m * n)! : ℝ) - log (n ! : ℝ) - n * log (m ! : ℝ)

theorem log_factorial_le (k : ℕ) : log (k ! : ℝ) ≤ k * log k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast k.factorial_pos) (by exact_mod_cast k.factorial_le_pow)

theorem le_log_factorial (k : ℕ) : k * log k - k ≤ log (k ! : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Stirling.le_log_factorial_stirling hk.ne'
  have h1 : 0 ≤ log (k : ℝ) := log_nonneg (by exact_mod_cast hk)
  have h2 : 0 ≤ log (2 * π) := log_nonneg (by nlinarith [two_le_pi])
  linarith

/-- `log M_N = (m-1)/m N log N + O(N)` with `N = mn` (source l.6450). -/
theorem abs_logPartCount_sub_le {m n : ℕ} (hm : 1 ≤ m) :
    |logPartCount m n - ((m : ℝ) - 1) / m * (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ))| ≤
      (1 + log m) * ((m * n : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logPartCount]
  have hnl : log ((m * n : ℕ) : ℝ) = log m + log n := by
    push_cast; exact log_mul hm0.ne' (by positivity)
  have hU := log_factorial_le (m * n)
  have hL := le_log_factorial (m * n)
  have hU' := log_factorial_le n
  have hL' := le_log_factorial n
  have hU'' := log_factorial_le m
  have hm! : 0 ≤ log (m ! : ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 m.factorial_ne_zero)
  simp only [logPartCount]
  rw [hnl] at hU hL ⊢
  push_cast at hU hL ⊢
  have e : ((m : ℝ) - 1) / m * (m * n * (log m + log n)) = (m - 1) * n * (log m + log n) := by
    field_simp
  rw [e, abs_le]
  have hmn : (n : ℝ) * log (m ! : ℝ) ≤ n * (m * log m) := mul_le_mul_of_nonneg_left hU'' hn0
  have hnn : 0 ≤ (n : ℝ) * log (m ! : ℝ) := mul_nonneg hn0 hm!
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor <;> nlinarith [mul_nonneg hn0 hlm, mul_nonneg (mul_nonneg hn0 hlm) (sub_nonneg.2 hm1)]

/-- The `s > 0` rate: `d(m-1)n/s log N - log M_N = (m-1)/m (d/s - 1) N log N + O(N)`
(source l.6466-6469). -/
theorem abs_entropy_rate_pos_sub_le {m n d : ℕ} {s : ℝ} (hm : 1 ≤ m) :
    |(d : ℝ) * ((m : ℝ) - 1) * n / s * log ((m * n : ℕ) : ℝ) - logPartCount m n -
        ((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) * (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ))| ≤
      (1 + log m) * ((m * n : ℕ) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (d : ℝ) * ((m : ℝ) - 1) * n / s * log ((m * n : ℕ) : ℝ) - logPartCount m n -
      ((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) * (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ)) =
      -(logPartCount m n - ((m : ℝ) - 1) / m * (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ))) := by
    push_cast
    field_simp
    ring
  rw [e, abs_neg]
  exact abs_logPartCount_sub_le hm

end Count

end KineticRiesz.Impl.LaneG.FailEnt
