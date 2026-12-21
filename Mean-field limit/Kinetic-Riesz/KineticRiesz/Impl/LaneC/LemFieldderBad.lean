module

public import KineticRiesz.Impl.LaneC.LemFieldderCentered
public import KineticRiesz.Impl.LaneC.LemFieldderLpW
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero
public import KineticRiesz.Impl.LaneC.LemFieldderA1Int
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaK
public import KineticRiesz.Impl.LaneC.ShiftsGood

/-!
# lem:fieldder node 7 (sec:shifts#good absorption, ledger F1): the bad event (l.2151-2152)

"An error `O_D(N^{-D})` for arbitrary `D` will be understood in estimates using the good event."
Steps A1-A3 of the proof of lem:fieldder (l.2253-2380) restrict to the good event `𝒢` of the
sources other than `j` (S2 `shift_good`, staged). This file bounds the complementary part.

* `lintegral_indicator_mul_le`: Hölder against an indicator, `E[1_B g] ≤ P(B)^{1-1/q} ‖g‖_q`.
* `Jprime_le_sup` / `Jsup_poly`: a deterministic, polynomial-in-`N` bound for `J'` in the regime.
* `pair_bad_le`: `E[1_B |L_t(z_l,z_n)|] ≤ P(B)^{1-1/q} C` for `(1+s) q < d`.
* `fieldder_bad_gen`: the field-derivative sum `(N-1)⁻¹ Σ_k (|∂₁P_ik||Δ_i| + |∂₂P_ik||Δ_k|)`,
  weighted by the score factors, on any measurable `B`.
* `fieldder_bad`: with `B` the measurable hull of `¬𝒢`, the bad part is `≤ C C_m N^{-A}` for every
  prescribed `A` (consumer: the lem:fieldder provider, which takes `A = 1 + c₂ d` so that the
  bound is `≤ C r^d / N`).
Hypotheses of `fieldder_bad` are exactly those of `shift_good`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal Interval

variable {d : ℕ}

/-- Hölder against an indicator: `E[1_B g] ≤ μ(B)^{1-1/q} ‖g‖_q`. -/
theorem lintegral_indicator_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {B : Set α} (hB : MeasurableSet B) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ}
    (hq : 1 < q) :
    ∫⁻ x, B.indicator 1 x * g x ∂μ ≤ μ B ^ (1 - 1 / q) * (∫⁻ x, g x ^ q ∂μ) ^ (1 / q) := by
  have hpq : q.conjExponent.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    ((measurable_one.indicator hB).aemeasurable) hg
  have hp0 : 0 < q.conjExponent := hpq.pos
  have e1 : ∫⁻ x, B.indicator (1 : α → ℝ≥0∞) x ^ q.conjExponent ∂μ = μ B := by
    have : (fun x => B.indicator (1 : α → ℝ≥0∞) x ^ q.conjExponent) = B.indicator 1 := by
      funext x
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx, hp0]
    rw [this, lintegral_indicator_one hB]
  have e2 : 1 / q.conjExponent = 1 - 1 / q := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  rw [e1, e2] at h
  exact h

/-- `2^{-m} = (1/2)^m`. -/
theorem two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2) ^ m := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- Some dyadic index beyond which every scale is below `M > 0`. -/
theorem exists_dyadic_lt_of_pos {M : ℝ} (hM : 0 < M) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hM (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun m hm => ?_⟩
  rw [two_rpow_neg_nat]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hn

/-- Deterministic bound for the dyadic majorant `g'_σ` (`0 ≤ σ ≤ H`, scales `M ≤ L ≤ r₀ ≤ 1`). -/
theorem gPrime_le_sup {N δ H α M r₀ σ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M)
    (hα : 0 ≤ α + 1) (hσ : 0 ≤ σ) (hσH : σ ≤ H) (hr₀ : r₀ ≤ 1) (z z' : Phase d) :
    gPrime N δ H α M r₀ σ z z' ≤
      H + 2 / M * (2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹) := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt_of_pos hM
  set X : ℝ := 2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  set F := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hF
  have h1 := ofReal_gPrime_le (d := d) (δ := δ) (α := α) hN hH hσ hσH hr₀ hn z z'
  have hterm : ∀ m ∈ F, fA H α m z z' + fB N δ H α m z z' ≤ ENNReal.ofReal X := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    set L : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hL
    have hL0 : 0 < L := by positivity
    have hA : fA H α m z z' ≤ ENNReal.ofReal (2 * H * M ^ (-α - 1)) := by
      unfold fA
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : L ^ (-α - 1) ≤ M ^ (-α - 1) := Real.rpow_le_rpow_of_nonpos hM hm'.1 (by linarith)
      have hP := posMaj_le_one (d := d) L (z.1 - z'.1)
      have hP0 := posMaj_nonneg (d := d) L (z.1 - z'.1)
      have : 0 ≤ 2 * H * L ^ (-α - 1) := by positivity
      calc 2 * H * L ^ (-α - 1) * posMaj L (z.1 - z'.1) ≤ 2 * H * L ^ (-α - 1) :=
            mul_le_of_le_one_right this hP
        _ ≤ 2 * H * M ^ (-α - 1) := by gcongr
    have hB : fB N δ H α m z z' ≤ ENNReal.ofReal ((N ^ (-1 + δ) * H)⁻¹) := by
      unfold fB
      refine ENNReal.ofReal_le_ofReal ?_
      have hδL := deltaL_pos (α := α) (δ := δ) hN hH hL0
      have hP := posMaj_le_one (d := d) L (z.1 - z'.1)
      have hP0 := posMaj_nonneg (d := d) L (z.1 - z'.1)
      have hQ := bandMaj_le_one (d := d) (deltaL N δ H α L) (z.2 - z'.2)
      have hQ0 := bandMaj_nonneg (d := d) (deltaL N δ H α L) (z.2 - z'.2)
      have hc0 : 0 ≤ L ^ (-α) * (deltaL N δ H α L)⁻¹ := by positivity
      have hPQ : posMaj L (z.1 - z'.1) * bandMaj (deltaL N δ H α L) (z.2 - z'.2) ≤ 1 :=
        (mul_le_mul hP hQ hQ0 zero_le_one).trans_eq (one_mul 1)
      have heq : L ^ (-α) * (deltaL N δ H α L)⁻¹ = (N ^ (-1 + δ) * H)⁻¹ := by
        unfold deltaL
        have : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL0 _
        field_simp
      calc L ^ (-α) * (deltaL N δ H α L)⁻¹ *
            (posMaj L (z.1 - z'.1) * bandMaj (deltaL N δ H α L) (z.2 - z'.2))
          ≤ L ^ (-α) * (deltaL N δ H α L)⁻¹ := mul_le_of_le_one_right hc0 hPQ
        _ = _ := heq
    calc fA H α m z z' + fB N δ H α m z z'
        ≤ ENNReal.ofReal (2 * H * M ^ (-α - 1)) + ENNReal.ofReal ((N ^ (-1 + δ) * H)⁻¹) :=
          add_le_add hA hB
      _ = ENNReal.ofReal X := by rw [hX, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hcount : ∑ m ∈ F, X ≤ 2 / M * X := by
    calc ∑ m ∈ F, X ≤ ∑ m ∈ F, X * ((1 / 2 : ℝ) ^ m / M) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' := (Finset.mem_filter.1 hm).2
          rw [two_rpow_neg_nat] at hm'
          have : 1 ≤ (1 / 2 : ℝ) ^ m / M := by rw [le_div_iff₀ hM]; linarith [hm'.1]
          nlinarith
      _ ≤ ∑ m ∈ Finset.range n, X * ((1 / 2 : ℝ) ^ m / M) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun m _ _ => by positivity
      _ = X / M * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ X / M * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
      _ = 2 / M * X := by ring
  have h2 : ENNReal.ofReal (gPrime N δ H α M r₀ σ z z') ≤
      ENNReal.ofReal (H + 2 / M * X) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_add hH.le (by positivity)]
    refine add_le_add le_rfl ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hX0]
    exact ENNReal.ofReal_le_ofReal hcount
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- Deterministic bound for `J'`: window length `≤ H` times the sup of `g'`. -/
theorem Jprime_le_sup {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M)
    (hα : 0 ≤ α + 1) (hr₀ : r₀ ≤ 1) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {t : ℝ} (ht : 0 ≤ t)
    (z z' : Phase d) :
    Jprime N δ H α M r₀ Zf t z z' ≤
      H * (H + 2 / M * (2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) := by
  set G : ℝ := H + 2 / M * (2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹) with hG
  have ht0 : max (t - H) 0 ≤ t := max_le (by linarith) ht
  have hb : ∀ w ∈ Ι (max (t - H) 0) t,
      ‖gPrime N δ H α M r₀ (t - w) (flowAt Zf w t z) (flowAt Zf w t z')‖ ≤ G := by
    intro w hw
    rw [Set.uIoc_of_le ht0] at hw
    have hσ0 : 0 ≤ t - w := by linarith [hw.2]
    have hσH : t - w ≤ H := by linarith [hw.1, le_max_left (t - H) 0]
    rw [Real.norm_of_nonneg (gPrime_nonneg hN hH hM hσ0 _ _)]
    exact gPrime_le_sup hN hH hM hα hσ0 hσH hr₀ _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |t - max (t - H) 0| ≤ H := by
    rw [abs_of_nonneg (by linarith)]; linarith [le_max_left (t - H) 0]
  have hG0 : 0 ≤ G := by positivity
  unfold Jprime
  calc _ ≤ ‖∫ w in (max (t - H) 0)..t,
        gPrime N δ H α M r₀ (t - w) (flowAt Zf w t z) (flowAt Zf w t z')‖ := Real.le_norm_self _
    _ ≤ G * |t - max (t - H) 0| := h
    _ ≤ G * H := mul_le_mul_of_nonneg_left hlen hG0
    _ = H * G := mul_comm _ _


/-- `‖Δ_l‖ ≤ (N-1)⁻¹ Σ_{n≠l} ‖L_t(z_l,z_n)‖`. -/
theorem enorm_DeltaK_le (K : Pos d → Pos d) (g : Phase d → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config d N) (l : Fin N) :
    ‖DeltaK K g Z l‖ₑ ≤ ENNReal.ofReal (((N : ℝ) - 1)⁻¹) *
      ∑ n ∈ Finset.univ.filter (fun n => n ≠ l),
        ‖K ((Z l).1 - (Z n).1) - vlasovForce K g (Z l).1‖ₑ := by
  unfold DeltaK
  rw [enorm_smul]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  rw [Real.enorm_of_nonneg h0]
  exact mul_le_mul' le_rfl (enorm_sum_le _ _)

/-- One centered pair on a measurable event: `E[1_B |L_t(z_l,z_n)|] ≤ P(B)^{1-1/q} C`
(Hölder with the `q`-th kernel moment, `(1+s) q < d`). -/
theorem pair_bad_le (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {q : ℝ} (hq : 1 < q)
    (hqd : (1 + s) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ (N : ℕ) (l n : Fin N), l ≠ n →
      ∀ B : Set (Config d N), MeasurableSet B →
      ∫⁻ Z, B.indicator 1 Z * ‖K ((Z l).1 - (Z n).1) - vlasovForce K (f t) (Z l).1‖ₑ
          ∂densAtN f t N ≤ densAtN f t N B ^ (1 - 1 / q) * ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀, hmom⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hq.le hqd
  obtain ⟨LF, hLF⟩ := force_lip_unif hd hK2 hs hKb hr hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hq0 : 0 ≤ 1 / q := by have : 0 < q := by linarith
                             positivity
  refine ⟨C₀ ^ (1 / q), Real.rpow_nonneg hC₀ _, fun t ht N l n hln B hB => ?_⟩
  have := ShiftsAux.isProbabilityMeasure_densAt hf₀ hsol ht
  have hFm : Measurable (vlasovForce K (f t)) := (hLF t ht).continuous.measurable
  set G : Phase d × Phase d → ℝ≥0∞ :=
    fun p => ‖K (p.1.1 - p.2.1) - vlasovForce K (f t) p.1.1‖ₑ with hG
  have hGm : Measurable G :=
    ((hKm.comp (measurable_fst.fst.sub measurable_snd.fst)).sub
      (hFm.comp measurable_fst.fst)).enorm
  have hgm : Measurable fun Z : Config d N => G (Z l, Z n) :=
    hGm.comp ((measurable_pi_apply l).prodMk (measurable_pi_apply n))
  have h1 := lintegral_indicator_mul_le (densAtN f t N) hB hgm.aemeasurable hq
  have e : ∫⁻ Z, G (Z l, Z n) ^ q ∂densAtN f t N =
      ∫⁻ p, G p ^ q ∂((densAt f t).prod (densAt f t)) :=
    lintegral_pi_pair (densAt f t) hln (hGm.pow_const q)
  have h2 : ∫⁻ Z, G (Z l, Z n) ^ q ∂densAtN f t N ≤ ENNReal.ofReal C₀ := by
    rw [e, lintegral_prod _ (hGm.pow_const q).aemeasurable]
    calc ∫⁻ a, ∫⁻ b, G (a, b) ^ q ∂densAt f t ∂densAt f t
        ≤ ∫⁻ _a, ENNReal.ofReal C₀ ∂densAt f t := lintegral_mono fun a => hmom t ht a.1
      _ = ENNReal.ofReal C₀ := by rw [lintegral_const, measure_univ, mul_one]
  calc _ ≤ _ := h1
    _ ≤ densAtN f t N B ^ (1 - 1 / q) * ENNReal.ofReal C₀ ^ (1 / q) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_rpow_of_nonneg hC₀ hq0]


/-- Number of sources `n ≠ l`. -/
theorem card_filter_ne_eq {N : ℕ} (l : Fin N) :
    (Finset.univ.filter (fun n : Fin N => n ≠ l)).card = N - 1 := by
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

theorem natCast_sub_one_ennreal {N : ℕ} (hN : 1 ≤ N) :
    ((N - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) - 1) := by
  rw [← ENNReal.ofReal_natCast, Nat.cast_sub hN, Nat.cast_one]

/-- Crude score bound `(x+b)^{-l} ≤ b^{-2}` for `x ≥ 0`, `0 < b ≤ 1`, `l ≤ 2`. -/
theorem score_le_inv_sq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hb1 : b ≤ 1) {l : ℕ} (hl : l ≤ 2) :
    (x + b)⁻¹ ^ l ≤ b⁻¹ ^ 2 := by
  have h1 : (x + b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  have h0 : 0 ≤ (x + b)⁻¹ := inv_nonneg.2 (by linarith)
  have hb' : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 hb1
  calc (x + b)⁻¹ ^ l ≤ b⁻¹ ^ l := pow_le_pow_left₀ h0 h1 l
    _ ≤ b⁻¹ ^ 2 := pow_le_pow_right₀ hb' hl

/-- **F1, generic bad-event bound** (convention l.2151: `O_D(N^{-D})` on the complement of the
good event). On any measurable event `B`, with derivative factors bounded by a deterministic `G`
and the score factors by `b^{-2}`, the field-derivative sum costs `≤ 2 C G b^{-4} P(B)^{1-1/q}`. -/
theorem fieldder_bad_gen (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {q : ℝ} (hq : 1 < q)
    (hqd : (1 + s) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ N : ℕ, 2 ≤ N → ∀ i j : Fin N,
      ∀ B : Set (Config d N), MeasurableSet B →
      ∀ a : Phase d → ℝ, (∀ z, 0 ≤ a z) → ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 → ∀ G : ℝ, 0 ≤ G →
      ∀ u v : Fin N → Config d N → ℝ, (∀ k Z, 0 ≤ u k Z ∧ u k Z ≤ G) →
        (∀ k Z, 0 ≤ v k Z ∧ v k Z ≤ G) →
      ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal ((a (Z i) + b)⁻¹ ^ li) *
          ENNReal.ofReal ((a (Z j) + b)⁻¹ ^ lj) *
          ENNReal.ofReal (((N : ℝ) - 1)⁻¹ *
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
              (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖)) ∂densAtN f t N ≤
        ENNReal.ofReal (2 * C * G * b⁻¹ ^ 4) * densAtN f t N B ^ (1 - 1 / q) := by
  obtain ⟨C, hC0, hpair⟩ := pair_bad_le hd hK2 hs hKb hr hw hf₀ hsol hZ hq hqd
  obtain ⟨LF, hLF⟩ := force_lip_unif hd hK2 hs hKb hr hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  refine ⟨C, hC0, fun t ht N hN i j B hB a ha b hb hb1 li lj hli hlj G hG u v hu hv => ?_⟩
  have hFm : Measurable (vlasovForce K (f t)) := (hLF t ht).continuous.measurable
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  set c0 : ℝ := ((N : ℝ) - 1)⁻¹ with hc0
  have hc00 : 0 ≤ c0 := inv_nonneg.2 hN1
  set μ := densAtN f t N with hμ
  set Fk := Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hFk
  set E : Fin N → Fin N → Config d N → ℝ≥0∞ := fun l n Z =>
    ‖K ((Z l).1 - (Z n).1) - vlasovForce K (f t) (Z l).1‖ₑ with hE
  have hEm : ∀ l n, Measurable (E l n) := fun l n =>
    ((hKm.comp (((measurable_pi_apply l).fst).sub ((measurable_pi_apply n).fst))).sub
      (hFm.comp (measurable_pi_apply l).fst)).enorm
  set Lsum : Config d N → ℝ≥0∞ := fun Z =>
    ∑ k ∈ Fk, (∑ n ∈ Finset.univ.filter (fun n => n ≠ i), E i n Z +
      ∑ n ∈ Finset.univ.filter (fun n => n ≠ k), E k n Z) with hLsum
  set cR : ℝ := b⁻¹ ^ 2 * b⁻¹ ^ 2 * (G * c0) * c0 with hcR
  have hcR0 : 0 ≤ cR := by positivity
  have hcE : ENNReal.ofReal cR = ENNReal.ofReal (b⁻¹ ^ 2) * ENNReal.ofReal (b⁻¹ ^ 2) *
      ENNReal.ofReal (G * c0) * ENNReal.ofReal c0 := by
    rw [hcR, ENNReal.ofReal_mul (show 0 ≤ b⁻¹ ^ 2 * b⁻¹ ^ 2 * (G * c0) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ b⁻¹ ^ 2 * b⁻¹ ^ 2 by positivity),
      ENNReal.ofReal_mul (show 0 ≤ b⁻¹ ^ 2 by positivity)]
  -- pointwise domination
  have hpt : ∀ Z, B.indicator 1 Z * ENNReal.ofReal ((a (Z i) + b)⁻¹ ^ li) *
          ENNReal.ofReal ((a (Z j) + b)⁻¹ ^ lj) *
          ENNReal.ofReal (c0 * ∑ k ∈ Fk,
            (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖)) ≤
        ENNReal.ofReal cR * (B.indicator 1 Z * Lsum Z) := by
    intro Z
    by_cases hZB : Z ∈ B
    swap
    · simp [hZB]
    simp only [Set.indicator_of_mem hZB, Pi.one_apply, one_mul]
    have hX : ENNReal.ofReal (c0 * ∑ k ∈ Fk,
          (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖)) ≤
        ENNReal.ofReal (G * c0) * ENNReal.ofReal c0 * Lsum Z := by
      have hr1 : c0 * ∑ k ∈ Fk, (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖) ≤
          G * c0 * ∑ k ∈ Fk, (‖DeltaK K (f t) Z i‖ + ‖DeltaK K (f t) Z k‖) := by
        calc c0 * ∑ k ∈ Fk, (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖)
            ≤ c0 * ∑ k ∈ Fk, G * (‖DeltaK K (f t) Z i‖ + ‖DeltaK K (f t) Z k‖) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hc00
              have h1 := mul_le_mul_of_nonneg_right (hu k Z).2 (norm_nonneg (DeltaK K (f t) Z i))
              have h2 := mul_le_mul_of_nonneg_right (hv k Z).2 (norm_nonneg (DeltaK K (f t) Z k))
              linarith
          _ = G * c0 * ∑ k ∈ Fk, (‖DeltaK K (f t) Z i‖ + ‖DeltaK K (f t) Z k‖) := by
              rw [← Finset.mul_sum]; ring
      refine (ENNReal.ofReal_le_ofReal hr1).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, mul_add]
      exact add_le_add (enorm_DeltaK_le K (f t) hN Z i) (enorm_DeltaK_le K (f t) hN Z k)
    have hSi := ENNReal.ofReal_le_ofReal (score_le_inv_sq (ha (Z i)) hb hb1 hli)
    have hSj := ENNReal.ofReal_le_ofReal (score_le_inv_sq (ha (Z j)) hb hb1 hlj)
    calc _ ≤ ENNReal.ofReal (b⁻¹ ^ 2) * ENNReal.ofReal (b⁻¹ ^ 2) *
          (ENNReal.ofReal (G * c0) * ENNReal.ofReal c0 * Lsum Z) :=
          mul_le_mul' (mul_le_mul' hSi hSj) hX
      _ = ENNReal.ofReal cR * Lsum Z := by rw [hcE]; ring
  -- the integral of the dominating sum
  have hind : Measurable (B.indicator (1 : Config d N → ℝ≥0∞)) := measurable_one.indicator hB
  have hFkc : Fk.card ≤ N - 1 := by
    have hsub : Fk ⊆ Finset.univ.erase i := fun k hk =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hk).2.1, Finset.mem_univ _⟩
    calc Fk.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  set Eb : ℝ≥0∞ := μ B ^ (1 - 1 / q) * ENNReal.ofReal C with hEb
  have hint : ∫⁻ Z, B.indicator 1 Z * Lsum Z ∂μ ≤
      ((N - 1 : ℕ) : ℝ≥0∞) * (2 * ((N - 1 : ℕ) : ℝ≥0∞) * Eb) := by
    have heq : (fun Z => B.indicator 1 Z * Lsum Z) = fun Z => ∑ k ∈ Fk,
        (∑ n ∈ Finset.univ.filter (fun n => n ≠ i), B.indicator 1 Z * E i n Z +
          ∑ n ∈ Finset.univ.filter (fun n => n ≠ k), B.indicator 1 Z * E k n Z) := by
      funext Z
      simp only [hLsum, Finset.mul_sum, mul_add]
    have hmi : ∀ l : Fin N, ∀ n ∈ Finset.univ.filter (fun n => n ≠ l),
        Measurable fun Z => B.indicator 1 Z * E l n Z := fun l n _ => hind.mul (hEm l n)
    have hsi : ∀ l : Fin N, Measurable fun Z =>
        ∑ n ∈ Finset.univ.filter (fun n => n ≠ l), B.indicator 1 Z * E l n Z := fun l =>
      Finset.measurable_sum _ fun n hn => hmi l n hn
    have hmk : ∀ k ∈ Fk, Measurable fun Z =>
        (∑ n ∈ Finset.univ.filter (fun n => n ≠ i), B.indicator 1 Z * E i n Z +
          ∑ n ∈ Finset.univ.filter (fun n => n ≠ k), B.indicator 1 Z * E k n Z) := fun k _ =>
      (hsi i).add (hsi k)
    rw [heq, lintegral_finsetSum _ hmk]
    calc ∑ k ∈ Fk, ∫⁻ Z, (∑ n ∈ Finset.univ.filter (fun n => n ≠ i), B.indicator 1 Z * E i n Z +
          ∑ n ∈ Finset.univ.filter (fun n => n ≠ k), B.indicator 1 Z * E k n Z) ∂μ
        ≤ ∑ k ∈ Fk, (∑ n ∈ Finset.univ.filter (fun n => n ≠ i), Eb +
            ∑ n ∈ Finset.univ.filter (fun n => n ≠ k), Eb) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [lintegral_add_left (hsi i), lintegral_finsetSum _ (hmi i),
            lintegral_finsetSum _ (hmi k)]
          refine add_le_add (Finset.sum_le_sum fun n hn => ?_) (Finset.sum_le_sum fun n hn => ?_)
          · exact hpair t ht N i n (Ne.symm (Finset.mem_filter.1 hn).2) B hB
          · exact hpair t ht N k n (Ne.symm (Finset.mem_filter.1 hn).2) B hB
      _ = (Fk.card : ℝ≥0∞) * (2 * ((N - 1 : ℕ) : ℝ≥0∞) * Eb) := by
          simp only [Finset.sum_const, card_filter_ne_eq, nsmul_eq_mul]
          ring
      _ ≤ ((N - 1 : ℕ) : ℝ≥0∞) * (2 * ((N - 1 : ℕ) : ℝ≥0∞) * Eb) := by
          gcongr
  have hfin : ENNReal.ofReal cR * (((N - 1 : ℕ) : ℝ≥0∞) * (2 * ((N - 1 : ℕ) : ℝ≥0∞) * Eb)) =
      ENNReal.ofReal (cR * (((N : ℝ) - 1) * (2 * ((N : ℝ) - 1) * C))) * μ B ^ (1 - 1 / q) := by
    rw [natCast_sub_one_ennreal (by omega), hEb,
      ENNReal.ofReal_mul hcR0, ENNReal.ofReal_mul hN1,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * ((N : ℝ) - 1) by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    ring
  have hreal : cR * (((N : ℝ) - 1) * (2 * ((N : ℝ) - 1) * C)) = 2 * C * G * b⁻¹ ^ 4 := by
    have hne : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [hcR, hc0]
    field_simp
  calc _ ≤ ∫⁻ Z, ENNReal.ofReal cR * (B.indicator 1 Z * Lsum Z) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal cR * ∫⁻ Z, B.indicator 1 Z * Lsum Z ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal cR * (((N - 1 : ℕ) : ℝ≥0∞) * (2 * ((N - 1 : ℕ) : ℝ≥0∞) * Eb)) :=
        mul_le_mul' le_rfl hint
    _ = _ := by rw [hfin, hreal]


/-- Polynomial size of the deterministic `J'` bound in the regime (`N^{-K₀} ≤ M ≤ H ≤ 1`). -/
theorem Jsup_poly {N δ H α M K₀ : ℝ} (hN : 1 ≤ N) (hH1 : H ≤ 1) (hMH : M ≤ H) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hα0 : 0 ≤ α) (hδ : 0 ≤ δ) :
    H * (H + 2 / M * (2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) + H ^ 2 ≤
      8 * N * N ^ (K₀ * (α + 2)) := by
  have hN0 : 0 < N := by linarith
  have hH : 0 < H := hM.trans_le hMH
  have hX1 : 1 ≤ M⁻¹ := (one_le_inv₀ hM).2 (hMH.trans hH1)
  have hXY : M⁻¹ ≤ N ^ K₀ := by
    have := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hMK
    rwa [Real.rpow_neg hN0.le, inv_inv] at this
  have hY1 : 1 ≤ N ^ K₀ := hX1.trans hXY
  have hMa : M ^ (-α - 1) = M⁻¹ ^ (α + 1) := by
    rw [Real.inv_rpow hM.le, ← Real.rpow_neg hM.le]; ring_nf
  have hNd : (N ^ (-1 + δ))⁻¹ ≤ N := by
    rw [← Real.rpow_neg hN0.le]
    calc N ^ (-(-1 + δ)) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = N := Real.rpow_one N
  have hYa : (N ^ K₀) ^ (α + 2) = N ^ (K₀ * (α + 2)) := by rw [← Real.rpow_mul hN0.le]
  have hXa : M⁻¹ ^ (α + 2) ≤ N ^ (K₀ * (α + 2)) :=
    (Real.rpow_le_rpow (by linarith) hXY (by linarith)).trans hYa.le
  have hYW : N ^ K₀ ≤ N ^ (K₀ * (α + 2)) := by
    rw [← hYa]
    calc N ^ K₀ = (N ^ K₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N ^ K₀) ^ (α + 2) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hXX : M⁻¹ * M⁻¹ ^ (α + 1) = M⁻¹ ^ (α + 2) := by
    rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add (by linarith : (0 : ℝ) < M⁻¹) 1 (α + 1),
      Real.rpow_one]
  have hNd0 : N ^ (-1 + δ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have e : H * (H + 2 / M * (2 * H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹)) + H ^ 2 =
      2 * H ^ 2 + 4 * H ^ 2 * (M⁻¹ * M⁻¹ ^ (α + 1)) + 2 * M⁻¹ * (N ^ (-1 + δ))⁻¹ := by
    rw [hMa]; field_simp; ring
  rw [e, hXX]
  set W := N ^ (K₀ * (α + 2)) with hW
  have hW1 : 1 ≤ W := hY1.trans hYW
  have hH2 : H ^ 2 ≤ 1 := by nlinarith
  have hXa0 : 0 ≤ M⁻¹ ^ (α + 2) := by positivity
  have a1 : H ^ 2 * M⁻¹ ^ (α + 2) ≤ 1 * W := mul_le_mul hH2 hXa hXa0 zero_le_one
  have a2 : M⁻¹ * (N ^ (-1 + δ))⁻¹ ≤ W * N :=
    mul_le_mul (hXY.trans hYW) hNd (by positivity) (by linarith)
  have a3 : W ≤ N * W := le_mul_of_one_le_left (by linarith) hN
  have a4 : 1 ≤ N * W := by nlinarith
  nlinarith

/-- **F1, bad-event bound for lem:fieldder** (convention l.2151, "an error `O_D(N^{-D})` for
arbitrary `D` will be understood in estimates using the good event"). Take for `B` the measurable
hull of the complement of the good event of the sources other than `j` (S2 `shift_good`). With the
derivative factors bounded by the majorant (`fieldder_majorant` form) and `b ≥ N^{-A_b}`, the
field-derivative sum on `B` is `≤ C C_m N^{-A}` for any prescribed `A`. -/
theorem fieldder_bad (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ)
    (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A Ab : ℝ, 0 ≤ Ab → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin N,
      ∀ a : Phase d → ℝ, (∀ z, 0 ≤ a z) → ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 → ∀ Cm : ℝ, 0 ≤ Cm →
      ∀ u v : Fin N → Config d N → ℝ,
      (∀ k Z, 0 ≤ u k Z ∧
        u k Z ≤ Cm * Jprime N δ H (alpha d e) M r₀ Zf t (Z i) (Z k) + Cm * H ^ 2) →
      (∀ k Z, 0 ≤ v k Z ∧ v k Z ≤ Cm * Jprime N δ H (alpha d e) M r₀ Zf t (Z i) (Z k)) →
      ∫⁻ Z, (toMeasurable (densAtN f t N)
            {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z}).indicator 1 Z *
          ENNReal.ofReal ((a (Z i) + b)⁻¹ ^ li) * ENNReal.ofReal ((a (Z j) + b)⁻¹ ^ lj) *
          ENNReal.ofReal (((N : ℝ) - 1)⁻¹ *
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
              (u k Z * ‖DeltaK K (f t) Z i‖ + v k Z * ‖DeltaK K (f t) Z k‖)) ∂densAtN f t N ≤
        ENNReal.ofReal (C * Cm * (N : ℝ) ^ (-A)) := by
  intro δ hδ0 hδ1 A Ab hAb
  have hd : 2 ≤ d := by omega
  have h1s : 1 + s < d := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hrange
  have hs1 : 0 < 1 + s := by linarith
  set q : ℝ := ((d : ℝ) + (1 + s)) / (2 * (1 + s)) with hqdef
  have hq : 1 < q := by rw [hqdef, lt_div_iff₀ (by positivity)]; linarith
  have hqd : (1 + s) * q < d := by
    rw [hqdef, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨C₁, hC₁, hgen⟩ := fieldder_bad_gen hd hKreg hs0 hK hrange hw hf₀ hf hZ hq hqd
  have hq0 : 0 < q := by linarith
  set θ : ℝ := 1 - 1 / q with hθdef
  have hθ : 0 < θ := by
    rw [hθdef, sub_pos, div_lt_one hq0]; exact hq
  set α : ℝ := alpha d e with hαdef
  have hα1 : 1 ≤ α := by linarith
  set D : ℝ := (A + 1 + K₀ * (α + 2) + 4 * Ab) / θ with hDdef
  have hDθ : D * θ = A + 1 + K₀ * (α + 2) + 4 * Ab := by rw [hDdef]; field_simp
  obtain ⟨Cs, N₀, hgood⟩ := shift_good hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1 D
  set Cs' : ℝ := max Cs 0 with hCs'
  have hCs0 : 0 ≤ Cs' := le_max_right _ _
  refine ⟨16 * C₁ * Cs' ^ θ, by positivity, N₀, fun N hN H M hR t ht i j a ha b hb hb1 li lj
    hli hlj Cm hCm u v hu hv => ?_⟩
  have hr₀1 : r₀ ≤ 1 := by
    obtain ⟨n₀, h⟩ := hr₀d
    rw [h]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.2 (Nat.cast_nonneg _))
  have hNr : (2 : ℝ) ≤ N := hR.1
  have hN2 : 2 ≤ N := by exact_mod_cast hNr
  have hN0 : (0 : ℝ) < N := by linarith
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hMK
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hMH
  have hH1 : H ≤ 1 := hR.2.2.2.2.2.2.2.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hN0 _).trans_le hb
  set Jsup : ℝ := H * (H + 2 / M * (2 * H * M ^ (-α - 1) + ((N : ℝ) ^ (-1 + δ) * H)⁻¹))
    with hJsup
  have hJ : ∀ z z', Jprime N δ H α M r₀ Zf t z z' ≤ Jsup := fun z z' =>
    Jprime_le_sup hN0 hH hM (by linarith) hr₀1 Zf ht.1 z z'
  have hJ0 : 0 ≤ Jsup := by positivity
  set G : ℝ := Cm * (Jsup + H ^ 2) with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hu' : ∀ k Z, 0 ≤ u k Z ∧ u k Z ≤ G := fun k Z => ⟨(hu k Z).1, (hu k Z).2.trans (by
    rw [hGdef, mul_add]; gcongr; exact hJ _ _)⟩
  have hv' : ∀ k Z, 0 ≤ v k Z ∧ v k Z ≤ G := fun k Z => ⟨(hv k Z).1, (hv k Z).2.trans (by
    rw [hGdef, mul_add]
    have := mul_le_mul_of_nonneg_left (hJ (Z i) (Z k)) hCm
    have : 0 ≤ Cm * H ^ 2 := by positivity
    linarith)⟩
  set B := toMeasurable (densAtN f t N)
    {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z} with hBdef
  have hgen' := hgen t ht N hN2 i j B (measurableSet_toMeasurable _ _) a ha b hb0 hb1 li lj
    hli hlj G hG0 u v hu' hv'
  have hND : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  have hμB : densAtN f t N B ≤ ENNReal.ofReal (Cs' * (N : ℝ) ^ (-D)) := by
    rw [hBdef, measure_toMeasurable]
    exact (hgood N hN H M hR t ht _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hND))
  have hμθ : densAtN f t N B ^ θ ≤ ENNReal.ofReal (Cs' ^ θ * (N : ℝ) ^ (-D * θ)) := by
    refine (ENNReal.rpow_le_rpow hμB hθ.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le, Real.mul_rpow hCs0 hND,
      ← Real.rpow_mul hN0.le]
  have hGp : G ≤ Cm * (8 * N * (N : ℝ) ^ (K₀ * (α + 2))) :=
    mul_le_mul_of_nonneg_left (Jsup_poly (by linarith) hH1 hMH hM hMK (by linarith) hδ0.le) hCm
  have hbinv : b⁻¹ ≤ (N : ℝ) ^ Ab := by
    have := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hb
    rwa [Real.rpow_neg hN0.le, inv_inv] at this
  have hpow : (N : ℝ) * (N : ℝ) ^ (K₀ * (α + 2)) * ((N : ℝ) ^ Ab) ^ 4 * (N : ℝ) ^ (-D * θ) =
      (N : ℝ) ^ (-A) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ Ab) 4, ← Real.rpow_mul hN0.le]
    conv_lhs => rw [show ((N : ℝ)) = (N : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    have : -D * θ = -(D * θ) := by ring
    rw [this, hDθ]; push_cast; ring
  have hfinal : 2 * C₁ * G * b⁻¹ ^ 4 * (Cs' ^ θ * (N : ℝ) ^ (-D * θ)) ≤
      16 * C₁ * Cs' ^ θ * Cm * (N : ℝ) ^ (-A) := by
    calc 2 * C₁ * G * b⁻¹ ^ 4 * (Cs' ^ θ * (N : ℝ) ^ (-D * θ))
        ≤ 2 * C₁ * (Cm * (8 * N * (N : ℝ) ^ (K₀ * (α + 2)))) * ((N : ℝ) ^ Ab) ^ 4 *
            (Cs' ^ θ * (N : ℝ) ^ (-D * θ)) := by
          gcongr
      _ = 16 * C₁ * Cs' ^ θ * Cm * ((N : ℝ) * (N : ℝ) ^ (K₀ * (α + 2)) * ((N : ℝ) ^ Ab) ^ 4 *
            (N : ℝ) ^ (-D * θ)) := by ring
      _ = 16 * C₁ * Cs' ^ θ * Cm * (N : ℝ) ^ (-A) := by rw [hpow]
  calc _ ≤ ENNReal.ofReal (2 * C₁ * G * b⁻¹ ^ 4) * densAtN f t N B ^ θ := hgen'
    _ ≤ ENNReal.ofReal (2 * C₁ * G * b⁻¹ ^ 4) *
          ENNReal.ofReal (Cs' ^ θ * (N : ℝ) ^ (-D * θ)) := mul_le_mul' le_rfl hμθ
    _ = ENNReal.ofReal (2 * C₁ * G * b⁻¹ ^ 4 * (Cs' ^ θ * (N : ℝ) ^ (-D * θ))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end KineticRiesz.Impl.LaneC.LemFieldderAux
