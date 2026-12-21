module

public import KineticRiesz.Impl.LaneC.LemFieldderA2T2
public import KineticRiesz.Impl.LaneC.LemFieldderDerivSum
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaK

/-!
# lem:fieldder provider support: pointwise split and assembly (l.2253-2280)

`field_split`: `Σ_l (∂_{v_l} P_i) Δ_l` with `P_i = (N-1)⁻¹ Σ_{k∈S} P(z_i,z_k)` splits into the A1 part (labels
`n ∈ {k, j}` and `{i, j}`) and the A2 part (`a2Sum`, the remaining double sum). `a2_integrate`: integrate the
label `j` first (fiber bound), the target `z_i` last. `fieldder_assemble`: the bad-event / A1 / A2 three-term bound
for a generic pair kernel `P`. Consumer: `fieldder_generic` (LemFieldderGeneric).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}




/-- Splitting the full sum into the three labels `i, j, k` and the rest. -/
theorem sum_univ_three {V : Type*} [AddCommGroup V] {N : ℕ} {i j k : Fin N} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (g : Fin N → V) :
    ∑ n, g n = g i + g j + g k +
      ∑ n ∈ (Finset.univ.filter (fun n => n ≠ i ∧ n ≠ j)).filter (· ≠ k), g n := by
  classical
  rw [Finset.filter_filter, Finset.sum_filter]
  have e : ∀ n, g n = (if n = i then g n else 0) + (if n = j then g n else 0) +
      (if n = k then g n else 0) + (if (n ≠ i ∧ n ≠ j) ∧ n ≠ k then g n else 0) := by
    intro n
    by_cases h1 : n = i
    · subst h1; simp [hij, hik]
    · by_cases h2 : n = j
      · subst h2; simp [h1, hjk]
      · by_cases h3 : n = k
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  conv_lhs => rw [Finset.sum_congr rfl fun n _ => e n]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_filter_ne_eq {V : Type*} [AddCommGroup V] {N : ℕ} (l : Fin N) (g : Fin N → V) :
    ∑ n ∈ Finset.univ.filter (· ≠ l), g n = ∑ n, g n - g l := by
  classical
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _)]

/-- **Pointwise split of `Σ_l (∂_{v_l} P_i) Δ_l`** (l.2253-2259): the labels `n ∈ {i, j, k}` of the
centred field (A1 part) and the rest (A2 part, `n ∈ S \ {k}`). -/
theorem field_split {N : ℕ} {i j : Fin N} (hij : i ≠ j) (Z : Config d N) (c : ℝ)
    (L : Phase d → Phase d → Pos d) (D1 D2 : Fin N → (Pos d →L[ℝ] Pos d)) :
    ‖c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        (D1 k (c • ∑ n ∈ Finset.univ.filter (· ≠ i), L (Z i) (Z n)) +
          D2 k (c • ∑ n ∈ Finset.univ.filter (· ≠ k), L (Z k) (Z n)))‖ ≤
      c ^ 2 * ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (‖D1 k‖ * (‖L (Z i) (Z k)‖ + ‖L (Z i) (Z j)‖) +
            ‖D2 k‖ * (‖L (Z k) (Z i)‖ + ‖L (Z k) (Z j)‖)) +
        c ^ 2 * ‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          ∑ n ∈ (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)).filter (· ≠ k),
            (D1 k (L (Z i) (Z n)) + D2 k (L (Z k) (Z n)))‖ := by
  classical
  set S := Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hS
  have hmem : ∀ k ∈ S, k ≠ i ∧ k ≠ j := fun k hk => by
    simpa only [hS, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  have key : ∀ k ∈ S, D1 k (c • ∑ n ∈ Finset.univ.filter (· ≠ i), L (Z i) (Z n)) +
      D2 k (c • ∑ n ∈ Finset.univ.filter (· ≠ k), L (Z k) (Z n)) =
      c • (D1 k (L (Z i) (Z k)) + D1 k (L (Z i) (Z j)) + D2 k (L (Z k) (Z i)) +
        D2 k (L (Z k) (Z j))) +
      c • ∑ n ∈ S.filter (· ≠ k), (D1 k (L (Z i) (Z n)) + D2 k (L (Z k) (Z n))) := by
    intro k hk
    obtain ⟨hki, hkj⟩ := hmem k hk
    have h1 := sum_univ_three hij (Ne.symm hki) (Ne.symm hkj) (fun n => L (Z i) (Z n))
    have h2 := sum_univ_three hij (Ne.symm hki) (Ne.symm hkj) (fun n => L (Z k) (Z n))
    rw [sum_filter_ne_eq, sum_filter_ne_eq, h1, h2, Finset.sum_add_distrib, ← map_sum, ← map_sum]
    simp only [map_smul, map_add, map_sub, smul_add, smul_sub]
    abel
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    smul_add, smul_smul, smul_smul, ← sq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      (sq_nonneg c)
    have a1 := (D1 k).le_opNorm (L (Z i) (Z k))
    have a2 := (D1 k).le_opNorm (L (Z i) (Z j))
    have a3 := (D2 k).le_opNorm (L (Z k) (Z i))
    have a4 := (D2 k).le_opNorm (L (Z k) (Z j))
    calc _ ≤ ‖D1 k (L (Z i) (Z k))‖ + ‖D1 k (L (Z i) (Z j))‖ + ‖D2 k (L (Z k) (Z i))‖ +
          ‖D2 k (L (Z k) (Z j))‖ := norm_add₄_le
      _ ≤ _ := by nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c)]

/-- Bad-event form: `‖c Σ_k (D1_k Δ_i + D2_k Δ_k)‖ ≤ c Σ_k (‖D1_k‖ |Δ_i| + ‖D2_k‖ |Δ_k|)`. -/
theorem field_bad_form {N : ℕ} (S : Finset (Fin N)) {c : ℝ} (hc : 0 ≤ c) (Δ : Fin N → Pos d)
    (D1 D2 : Fin N → (Pos d →L[ℝ] Pos d)) (i : Fin N) :
    ‖c • ∑ k ∈ S, (D1 k (Δ i) + D2 k (Δ k))‖ ≤ c * ∑ k ∈ S, (‖D1 k‖ * ‖Δ i‖ + ‖D2 k‖ * ‖Δ k‖) := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) hc
  exact (norm_add_le _ _).trans (add_le_add ((D1 k).le_opNorm _) ((D2 k).le_opNorm _))




theorem a2_integrand_measurable {E : Type*} [MeasurableSpace E] {N : ℕ} (i j : Fin N)
    {I : (Fin N → E) → ℝ≥0∞} (hI : Measurable I) {Si Sj : E → ℝ≥0∞} (hSi : Measurable Si)
    (hSj : Measurable Sj) {G : E → (Fin N → E) → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    Measurable fun Z : Fin N → E => I Z * Si (Z i) * Sj (Z j) * G (Z i) Z := by
  have hpi := measurable_pi_apply (X := fun _ : Fin N => E)
  exact ((hI.mul (hSi.comp (hpi i))).mul (hSj.comp (hpi j))).mul
    (hG.comp ((hpi i).prodMk measurable_id))

/-- **A2 integration order** (l.2285-2290): integrate `z_j` first against the hit (fiber bound `A`),
then the remaining labels at fixed `z_i` (bound `B` for `μ`-a.e. `z_i`), then `z_i`. -/
theorem a2_integrate {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) {I : (Fin N → E) → ℝ≥0∞} (hI : Measurable I)
    {Si Sj : E → ℝ≥0∞} (hSi : Measurable Si) (hSj : Measurable Sj)
    {G : E → (Fin N → E) → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (hGi : ∀ x Z y, G x (Function.update Z i y) = G x Z)
    (hGj : ∀ x Z y, G x (Function.update Z j y) = G x Z) {A B : ℝ≥0∞}
    (hfib : ∀ Z, ∫⁻ x, I (Function.update Z j x) * Sj x ∂μ ≤ A)
    (hB : ∀ᵐ x ∂μ, ∫⁻ Z, G x Z ∂(Measure.pi fun _ : Fin N => μ) ≤ B) :
    ∫⁻ Z, I Z * Si (Z i) * Sj (Z j) * G (Z i) Z ∂(Measure.pi fun _ : Fin N => μ) ≤
      A * B * ∫⁻ x, Si x ∂μ := by
  classical
  have hpi := measurable_pi_apply (X := fun _ : Fin N => E)
  have hGZ : Measurable fun Z : Fin N → E => G (Z i) Z := hG.comp ((hpi i).prodMk measurable_id)
  have hF : Measurable fun Z : Fin N → E => I Z * Si (Z i) * Sj (Z j) * G (Z i) Z :=
    ((hI.mul (hSi.comp (hpi i))).mul (hSj.comp (hpi j))).mul hGZ
  refine (lintegral_pi_le_of_update (fun _ : Fin N => μ) j hF
    (G := fun Z => A * (Si (Z i) * G (Z i) Z)) fun Z => ?_).trans ?_
  · simp only [Function.update_self, Function.update_of_ne hij, hGj]
    have hm : Measurable fun x => I (Function.update Z j x) * Sj x :=
      (hI.comp (measurable_update Z)).mul hSj
    have e : ∀ x, I (Function.update Z j x) * Si (Z i) * Sj x * G (Z i) Z =
        (Si (Z i) * G (Z i) Z) * (I (Function.update Z j x) * Sj x) := fun x => by ring
    simp_rw [e]
    rw [lintegral_const_mul _ hm, mul_comm A]
    exact mul_le_mul' le_rfl (hfib Z)
  · have hF2 : Measurable fun Z : Fin N → E => Si (Z i) * G (Z i) Z :=
      (hSi.comp (hpi i)).mul hGZ
    rw [lintegral_const_mul _ hF2, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [lintegral_pi_update (fun _ : Fin N => μ) i hF2]
    simp only [Function.update_self, hGi]
    have hm2 : Measurable (Function.uncurry fun (Z : Fin N → E) (x : E) => Si x * G x Z) :=
      (hSi.comp measurable_snd).mul (hG.comp (measurable_snd.prodMk measurable_fst))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    calc ∫⁻ x, ∫⁻ Z, Si x * G x Z ∂(Measure.pi fun _ : Fin N => μ) ∂μ
        = ∫⁻ x, Si x * ∫⁻ Z, G x Z ∂(Measure.pi fun _ : Fin N => μ) ∂μ := by
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
      _ ≤ ∫⁻ x, Si x * B ∂μ := lintegral_mono_ae (hB.mono fun x hx => mul_le_mul' le_rfl hx)
      _ = B * ∫⁻ x, Si x ∂μ := by rw [lintegral_mul_const _ hSi, mul_comm]


section assemble

theorem measurable_D1pair {P : Phase d → Phase d → Pos d}
    (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2) :
    Measurable fun p : Phase d × Phase d => fderiv ℝ (fun v => P (p.1.1, v) p.2) p.1.2 := by
  have hc : Continuous fun q : (Pos d × Phase d) × Pos d => P (q.1.1, q.2) q.1.2 :=
    hP.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hm := measurable_fderiv_with_param ℝ
    (f := fun (q : Pos d × Phase d) (v : Pos d) => P (q.1, v) q.2) hc
  exact hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem measurable_D2pair {P : Phase d → Phase d → Pos d}
    (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2) :
    Measurable fun p : Phase d × Phase d => fderiv ℝ (fun v => P p.1 (p.2.1, v)) p.2.2 := by
  have hc : Continuous fun q : (Phase d × Pos d) × Pos d => P q.1.1 (q.1.2, q.2) :=
    hP.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hm := measurable_fderiv_with_param ℝ
    (f := fun (q : Phase d × Pos d) (v : Pos d) => P q.1 (q.2, v)) hc
  exact hm.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- The A2 sum at target `z₀` (the off-diagonal field sum of `fieldder_A2_gen`). -/
@[expose] noncomputable def a2Sum (K : Pos d → Pos d) (g : Phase d → ℝ) (P : Phase d → Phase d → Pos d) {N : ℕ}
    (S : Finset (Fin N)) (z₀ : Phase d) (Z : Config d N) : Pos d :=
  ∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k),
    (fderiv ℝ (fun v => P (z₀.1, v) (Z k)) z₀.2 (K (z₀.1 - (Z n).1) - vlasovForce K g z₀.1) +
      fderiv ℝ (fun v => P z₀ ((Z k).1, v)) (Z k).2 (K ((Z k).1 - (Z n).1) - vlasovForce K g (Z k).1))

theorem measurable_a2Sum {K : Pos d → Pos d} {g : Phase d → ℝ}
    (hLm : Measurable (Function.uncurry fun x y : Phase d => K (x.1 - y.1) - vlasovForce K g x.1))
    {P : Phase d → Phase d → Pos d} (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2) {N : ℕ}
    (S : Finset (Fin N)) :
    Measurable fun p : Phase d × Config d N => a2Sum K g P S p.1 p.2 := by
  have h1 := measurable_D1pair hP
  have h2 := measurable_D2pair hP
  have hpi := measurable_pi_apply (X := fun _ : Fin N => Phase d)
  unfold a2Sum
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ => ?_
  refine Measurable.add ?_ ?_
  · exact measurable_clm_apply (h1.comp (measurable_fst.prodMk ((hpi k).comp measurable_snd)))
      (hLm.comp (measurable_fst.prodMk ((hpi n).comp measurable_snd)))
  · exact measurable_clm_apply (h2.comp (measurable_fst.prodMk ((hpi k).comp measurable_snd)))
      (hLm.comp (((hpi k).comp measurable_snd).prodMk ((hpi n).comp measurable_snd)))

theorem a2Sum_update {K : Pos d → Pos d} {g : Phase d → ℝ} {P : Phase d → Phase d → Pos d} {N : ℕ}
    {S : Finset (Fin N)} {m : Fin N} (hm : m ∉ S) (z₀ : Phase d) (Z : Config d N) (y : Phase d) :
    a2Sum K g P S z₀ (Function.update Z m y) = a2Sum K g P S z₀ Z := by
  unfold a2Sum
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ∈ S := (Finset.mem_filter.1 hn).1
  rw [Function.update_of_ne (by rintro rfl; exact hm hk),
    Function.update_of_ne (by rintro rfl; exact hm hn')]

/-- Pointwise form of the assembly (one configuration): bad part on `B`, A1 + A2 parts off `B`. -/
theorem assemble_pt {N : ℕ} {i j : Fin N} (hij : i ≠ j) (Z : Config d N) {c : ℝ} (hc : 0 ≤ c)
    (L : Phase d → Phase d → Pos d) (D1 D2 : Fin N → (Pos d →L[ℝ] Pos d)) {h si sj : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hsi : 0 ≤ si) (hsj : 0 ≤ sj) {ib ic : ℝ≥0∞}
    (hbc : (ib = 1 ∧ ic = 0) ∨ (ib = 0 ∧ ic = 1)) :
    ENNReal.ofReal (h * si * sj *
      ‖c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        (D1 k (c • ∑ n ∈ Finset.univ.filter (· ≠ i), L (Z i) (Z n)) +
          D2 k (c • ∑ n ∈ Finset.univ.filter (· ≠ k), L (Z k) (Z n)))‖) ≤
    ib * ENNReal.ofReal si * ENNReal.ofReal sj *
        ENNReal.ofReal (c * ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (‖D1 k‖ * ‖c • ∑ n ∈ Finset.univ.filter (· ≠ i), L (Z i) (Z n)‖ +
            ‖D2 k‖ * ‖c • ∑ n ∈ Finset.univ.filter (· ≠ k), L (Z k) (Z n)‖)) +
      (ENNReal.ofReal h * ic) * ENNReal.ofReal si * ENNReal.ofReal sj *
        ENNReal.ofReal (c ^ 2 * ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (‖D1 k‖ * (‖L (Z i) (Z k)‖ + ‖L (Z i) (Z j)‖) +
            ‖D2 k‖ * (‖L (Z k) (Z i)‖ + ‖L (Z k) (Z j)‖))) +
      (ENNReal.ofReal h * ic) * ENNReal.ofReal si * ENNReal.ofReal sj *
        (ENNReal.ofReal (c ^ 2) *
          ‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
            ∑ n ∈ (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)).filter (· ≠ k),
              (D1 k (L (Z i) (Z n)) + D2 k (L (Z k) (Z n)))‖ₑ) := by
  have hsplit := field_split hij Z c L D1 D2
  have hbad := field_bad_form (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) hc
    (fun l => c • ∑ n ∈ Finset.univ.filter (· ≠ l), L (Z l) (Z n)) D1 D2 i
  have hss : 0 ≤ si * sj := mul_nonneg hsi hsj
  have hA : 0 ≤ h * si * sj := mul_nonneg (mul_nonneg h0 hsi) hsj
  rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [one_mul, mul_zero, zero_mul, add_zero]
    rw [← ENNReal.ofReal_mul hsi, ← ENNReal.ofReal_mul hss]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc h]
    calc h * (si * sj) * _ ≤ 1 * (si * sj) * _ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hbad hss
  · simp only [zero_mul, mul_one, zero_add]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 hsi),
      ← ENNReal.ofReal_mul (sq_nonneg c), ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_add (mul_nonneg hA (by positivity)) (mul_nonneg hA (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit hA

theorem lintegral_le_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F X Y W : α → ℝ≥0∞} {a b c : ℝ≥0∞} (hpt : ∀ᵐ x ∂μ, F x ≤ X x + Y x + W x)
    (hY : Measurable Y) (hW : Measurable W) (hX : ∫⁻ x, X x ∂μ ≤ a) (hYb : ∫⁻ x, Y x ∂μ ≤ b)
    (hWb : ∫⁻ x, W x ∂μ ≤ c) : ∫⁻ x, F x ∂μ ≤ a + b + c := by
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ hW, lintegral_add_right _ hY]
  gcongr

/-- **Assembly of lem:fieldder** for a pair kernel `P` (`P_i = (N-1)⁻¹ Σ_{k≠i,j} P(z_i,z_k)`):
the hit-weighted `E[I S_i S_j |Σ_l (∂_{v_l}P_i) Δ_l|]` is bounded by the bad-event part (on `B`), the
A1 part and the A2 part (off `B`; A2: `z_j` first, `z_i` last). -/
theorem fieldder_assemble {N : ℕ} {i j : Fin N} (hij : i ≠ j) (μ : Measure (Phase d))
    [IsProbabilityMeasure μ] (K : Pos d → Pos d) (g : Phase d → ℝ)
    (hLm : Measurable (Function.uncurry fun x y : Phase d => K (x.1 - y.1) - vlasovForce K g x.1))
    (P : Phase d → Phase d → Pos d) (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2)
    (hdiff : ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ),
      ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        DifferentiableAt ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2 ∧
          DifferentiableAt ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2)
    (hit : Config d N → ℝ) (hhitm : Measurable hit) (hhit0 : ∀ Z, 0 ≤ hit Z)
    (hhit1 : ∀ Z, hit Z ≤ 1) (B : Set (Config d N)) (hB : MeasurableSet B)
    (si sj : Phase d → ℝ) (hsi : Measurable si) (hsj : Measurable sj) (hsi0 : ∀ x, 0 ≤ si x)
    (hsj0 : ∀ x, 0 ≤ sj x) {Cbad CA1 A Bv : ℝ≥0∞}
    (hbad : ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal (si (Z i)) * ENNReal.ofReal (sj (Z j)) *
        ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (‖fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2‖ * ‖DeltaK K g Z i‖ +
            ‖fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2‖ * ‖DeltaK K g Z k‖))
          ∂(Measure.pi fun _ : Fin N => μ) ≤ Cbad)
    (hA1 : ∫⁻ Z, (ENNReal.ofReal (hit Z) * Bᶜ.indicator 1 Z) * ENNReal.ofReal (si (Z i)) *
          ENNReal.ofReal (sj (Z j)) *
          ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2 *
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
              (‖fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2‖ *
                  (‖K ((Z i).1 - (Z k).1) - vlasovForce K g (Z i).1‖ +
                    ‖K ((Z i).1 - (Z j).1) - vlasovForce K g (Z i).1‖) +
                ‖fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2‖ *
                  (‖K ((Z k).1 - (Z i).1) - vlasovForce K g (Z k).1‖ +
                    ‖K ((Z k).1 - (Z j).1) - vlasovForce K g (Z k).1‖)))
          ∂(Measure.pi fun _ : Fin N => μ) ≤ CA1)
    (hfib : ∀ Z : Config d N, ∫⁻ x, (ENNReal.ofReal (hit (Function.update Z j x)) *
        Bᶜ.indicator 1 (Function.update Z j x)) * ENNReal.ofReal (sj x) ∂μ ≤ A)
    (hA2 : ∀ᵐ z₀ ∂μ, ∫⁻ Z, ‖a2Sum K g P (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) z₀ Z‖ₑ
        ∂(Measure.pi fun _ : Fin N => μ) ≤ Bv) :
    ∫⁻ Z, ENNReal.ofReal (hit Z * si (Z i) * sj (Z j) *
        ‖∑ l : Fin N, vDeriv (fun Z' : Config d N => ((N : ℝ) - 1)⁻¹ •
          ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), P (Z' i) (Z' k)) Z l
          (DeltaK K g Z l)‖) ∂(Measure.pi fun _ : Fin N => μ) ≤
      Cbad + CA1 + ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) * A * Bv *
        ∫⁻ x, ENNReal.ofReal (si x) ∂μ := by
  classical
  have hpi := measurable_pi_apply (X := fun _ : Fin N => Phase d)
  have hD1 := measurable_D1pair hP
  have hD2 := measurable_D2pair hP
  have hiS : i ∉ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by simp
  have hjS : j ∉ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by simp
  have hIm : Measurable fun Z : Config d N => ENNReal.ofReal (hit Z) * Bᶜ.indicator 1 Z :=
    hhitm.ennreal_ofReal.mul (measurable_one.indicator hB.compl)
  have hGm : Measurable (Function.uncurry fun (z₀ : Phase d) (Z : Config d N) =>
      ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) *
        ‖a2Sum K g P (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) z₀ Z‖ₑ) :=
    measurable_const.mul (measurable_a2Sum hLm hP _).enorm
  have hB' : ∀ᵐ z₀ ∂μ, ∫⁻ Z, ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) *
      ‖a2Sum K g P (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) z₀ Z‖ₑ
        ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) * Bv := by
    filter_upwards [hA2] with z₀ hz
    have hm : Measurable fun Z : Config d N =>
        ‖a2Sum K g P (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) z₀ Z‖ₑ :=
      ((measurable_a2Sum hLm hP _).comp (measurable_const.prodMk measurable_id)).enorm
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl hz
  have hW := a2_integrate μ hij hIm hsi.ennreal_ofReal hsj.ennreal_ofReal hGm
    (fun x Z y => by simp only [a2Sum_update hiS]) (fun x Z y => by simp only [a2Sum_update hjS])
    hfib hB'
  have hW' : _ ≤ ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) * A * Bv *
      ∫⁻ x, ENNReal.ofReal (si x) ∂μ := hW.trans (le_of_eq (by ring))
  refine lintegral_le_three ?_ ?_ ?_ hbad hA1 hW'
  · filter_upwards [hdiff] with Z hZ
    rw [sum_vDeriv_pair P _ hij Z (fun l => DeltaK K g Z l) (fun k hk => (hZ k hk).1)
      (fun k hk => (hZ k hk).2)]
    have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i
      linarith)
    have hbc : (B.indicator (1 : Config d N → ℝ≥0∞) Z = 1 ∧ Bᶜ.indicator (1 : Config d N → ℝ≥0∞) Z = 0) ∨
        (B.indicator (1 : Config d N → ℝ≥0∞) Z = 0 ∧ Bᶜ.indicator (1 : Config d N → ℝ≥0∞) Z = 1) := by
      by_cases hZB : Z ∈ B
      · exact Or.inl ⟨Set.indicator_of_mem hZB _,
          Set.indicator_of_notMem (show Z ∉ Bᶜ from fun h => h hZB) _⟩
      · exact Or.inr ⟨Set.indicator_of_notMem hZB _, Set.indicator_of_mem hZB _⟩
    exact assemble_pt hij Z hc0 (fun x y : Phase d => K (x.1 - y.1) - vlasovForce K g x.1)
      (fun k => fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2)
      (fun k => fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2) (hhit0 Z) (hhit1 Z)
      (hsi0 (Z i)) (hsj0 (Z j)) hbc
  · have hLp : ∀ a b : Fin N, Measurable fun Z : Config d N =>
        ‖K ((Z a).1 - (Z b).1) - vlasovForce K g (Z a).1‖ := fun a b =>
      (hLm.comp ((hpi a).prodMk (hpi b))).norm
    refine ((hIm.mul (hsi.comp (hpi i)).ennreal_ofReal).mul (hsj.comp (hpi j)).ennreal_ofReal).mul
      (Measurable.ennreal_ofReal (measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)))
    exact ((hD1.comp ((hpi i).prodMk (hpi k))).norm.mul ((hLp i k).add (hLp i j))).add
      ((hD2.comp ((hpi i).prodMk (hpi k))).norm.mul ((hLp k i).add (hLp k j)))
  · exact a2_integrand_measurable i j hIm hsi.ennreal_ofReal hsj.ennreal_ofReal hGm

end assemble

end KineticRiesz.Impl.LaneC.LemFieldderAux
