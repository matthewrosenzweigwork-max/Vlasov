module

public import KineticRiesz.Impl.LaneI.X7gIC2Alg
public import KineticRiesz.Impl.LaneI.X7gIC2Vol
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

/-!
# X7g IC.2 step (d), Markov and the mass bound (source l.8944-8950)

With `S = L^{-1}` the whitening of `centCov h`, the set `E = {v | |L (v - mu)|^2 <= R^2}` carries at least half of the
mass `m` when `R^2 = 2d/m` (Markov: `int |L (v - mu)|^2 h = d`), and `mass(E) <= b vol(E)`.  The ellipsoid volume
is `|det L|^(-1) R^d vol(B_1)`, which gives `m^(d+2) <= 4 (2d)^d vol(B_1)^2 b^2 det (centCov h)`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory Metric

/-- Markov-type splitting: the mass of `h` is at most `b vol(E)` plus the `q`-moment over `rho`. -/
theorem integral_le_ellipsoid_add {d : ℕ} {h : Pos d → ℝ} {b : ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hb : ∀ v, h v ≤ b) (hint : Integrable h volume) {E : Set (Pos d)} (hE : MeasurableSet E)
    (hEfin : volume E ≠ ⊤) {q : Pos d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hq0 : ∀ v, 0 ≤ q v)
    (hq : ∀ v, v ∉ E → ρ ≤ q v) (hqint : Integrable (fun v => q v * h v) volume) :
    ∫ v, h v ∂volume ≤ b * volume.real E + (∫ v, q v * h v ∂volume) / ρ := by
  have hIind : Integrable (E.indicator fun _ => b) volume :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEfin)
  have hsum : Integrable (fun v => E.indicator (fun _ => b) v + q v * h v / ρ) volume :=
    hIind.add (hqint.div_const ρ)
  have hpt : ∀ v, h v ≤ E.indicator (fun _ => b) v + q v * h v / ρ := by
    intro v
    by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv]
      have : 0 ≤ q v * h v / ρ := div_nonneg (mul_nonneg (hq0 v) (h0 v)) hρ.le
      linarith [hb v]
    · rw [Set.indicator_of_notMem hv, zero_add, le_div_iff₀ hρ]
      nlinarith [h0 v, hq v hv]
  calc ∫ v, h v ∂volume ≤ ∫ v, (E.indicator (fun _ => b) v + q v * h v / ρ) ∂volume :=
        integral_mono hint hsum hpt
    _ = b * volume.real E + (∫ v, q v * h v ∂volume) / ρ := by
        rw [integral_add hIind (hqint.div_const ρ), integral_indicator_const _ hE, integral_div]
        simp [smul_eq_mul, mul_comm]

/-- Pure real arithmetic of the last step: from `m/2 <= b a Rd w` and `Rd^2 m^d = (2d)^d`, `a^2 = Dq`. -/
theorem real_finish {d : ℕ} {m b a Rd ω Dq : ℝ} (hm : 0 < m) (hmain : m / 2 ≤ b * (a * (Rd * ω)))
    (hRd : Rd ^ 2 * m ^ d = (2 * (d : ℝ)) ^ d) (ha : a ^ 2 = Dq) :
    m ^ (d + 2) ≤ 4 * (2 * (d : ℝ)) ^ d * ω ^ 2 * b ^ 2 * Dq := by
  have h1 : (m / 2) ^ 2 ≤ (b * (a * (Rd * ω))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmain 2
  have h2 : (b * (a * (Rd * ω))) ^ 2 = b ^ 2 * a ^ 2 * (Rd ^ 2 * ω ^ 2) := by ring
  have h3 : 0 ≤ m ^ d := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  rw [h2, ha] at h4
  calc m ^ (d + 2) = 4 * ((m / 2) ^ 2 * m ^ d) := by ring
    _ ≤ 4 * (b ^ 2 * Dq * (Rd ^ 2 * ω ^ 2) * m ^ d) := by gcongr
    _ = 4 * (b ^ 2 * Dq * ω ^ 2 * (Rd ^ 2 * m ^ d)) := by ring
    _ = 4 * (2 * (d : ℝ)) ^ d * ω ^ 2 * b ^ 2 * Dq := by rw [hRd]; ring

/-- Step (d): `m^(d+2) <= 4 (2d)^d vol(B_1)^2 b^2 det (centCov h)` for positive mass. -/
theorem mass_pow_le {d : ℕ} (hd : 1 ≤ d) {b : ℝ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hb : ∀ v, h v ≤ b) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (hm : 0 < ∫ v : Pos d, h v) :
    (∫ v : Pos d, h v) ^ (d + 2) ≤
      4 * (2 * (d : ℝ)) ^ d * volume.real (ball (0 : Pos d) 1) ^ 2 * b ^ 2 * (centCov h).det := by
  have hPD := centCov_posDef h0 hint hint2 hm
  obtain ⟨L, hL, hLdet⟩ := exists_whiten hPD
  have hdetQ : 0 < (centCov h).det := hPD.det_pos
  have hLne : L.det ≠ 0 := by
    intro h0'
    rw [h0'] at hLdet
    simp at hLdet
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set m := ∫ v : Pos d, h v with hmdef
  set ρ : ℝ := 2 * (d : ℝ) / m with hρdef
  have hρ : 0 < ρ := by positivity
  set R : ℝ := Real.sqrt ρ with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr hρ
  have hR2 : R ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hq0 : ∀ v : Pos d, 0 ≤ ∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2 :=
    fun v => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hqint : Integrable (fun v : Pos d =>
      (∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2) * h v) volume := by
    have e : (fun v : Pos d => (∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2) * h v) =
        fun v => ∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2 * h v :=
      funext fun v => Finset.sum_mul _ _ _
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_quad_centCov h0 hint hint2 (L i)
  have hqE : ∀ v : Pos d, v ∉ ellipsoid L (cmean h) R →
      R ^ 2 ≤ ∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2 := by
    intro v hv
    simp only [ellipsoid, Set.mem_ofPred_eq, not_le] at hv
    exact hv.le
  have hmass := integral_le_ellipsoid_add h0 hb hint (measurableSet_ellipsoid L (cmean h) R)
    (volume_ellipsoid_ne_top hLne (cmean h) hR.le) (pow_pos hR 2) hq0 hqE hqint
  rw [integral_whitened_sq h0 hint hint2 hL, hR2] at hmass
  have hhalf : (d : ℝ) / ρ = m / 2 := by
    rw [hρdef]; field_simp
  rw [hhalf, volume_real_ellipsoid hLne (cmean h) hR.le] at hmass
  have hmain : m / 2 ≤ b * (|L.det|⁻¹ * (R ^ d * volume.real (ball (0 : Pos d) 1))) := by
    linarith
  have hRd : (R ^ d) ^ 2 * m ^ d = (2 * (d : ℝ)) ^ d := by
    have e1 : (R ^ d) ^ 2 = (R ^ 2) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, hR2, ← mul_pow, hρdef]
    congr 1
    field_simp
  have ha : (|L.det|⁻¹) ^ 2 = (centCov h).det := by
    rw [inv_pow, sq_abs]
    exact (eq_inv_of_mul_eq_one_right hLdet).symm
  exact real_finish hm hmain hRd ha

end KineticRiesz.Impl.LaneI.X7gIC2
