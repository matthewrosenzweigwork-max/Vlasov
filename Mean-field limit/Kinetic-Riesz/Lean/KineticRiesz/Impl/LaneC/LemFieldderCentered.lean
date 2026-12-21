module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatPos
public import KineticRiesz.Impl.LaneC.LemFieldderLpGen
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff
public import KineticRiesz.Impl.LaneB.LemStatsD1
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Frozen.LaneC.Sec2.DensAtN

/-!
# lem:fieldder, node sec:der#centered-field (l.2153-2165, consumed at l.2318-2341)

"For fixed target `z` the expected absolute value of the normalized sum of `L_t(z,z_k)` over any
subset of independent sources is small", with `L_t(z,z') = K(x-x') - F_t(x)`.

Route (PRD proposal, see the lane C handback): instead of splitting `K` at `s = N^{-1/d}` (exact rate
`N^{-η}`), apply eq:singlemoment (lane B `cond_singlemoment`) at an exponent `p ∈ [1,2]` with
`(1+s) p < d`, coordinatewise, using the uniform moment `sup_x E|L_t(x,·)|^p ≤ C`. This gives
`E|Σ_{n∈A} L_t(z,z_n)|^p ≤ C |A|`, hence `E|Σ_{n∈A} L_t(z,z_n)| ≤ C |A|^{1/p}`. In step A2 the first
bound becomes `C H² N^{1/p₀ + 1/p - 2} ≤ C H² N^{-η_*}`, exactly the exponent of the second A2 bound
(`young_exponents`, conjunct `1/p₀ + 1/p - 2 ≤ -η_*`). The headline is unchanged.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `|K(y)| ≤ C_K' (1 + |y|^{-(1+s)})` for `y ≠ 0`, `C_K' = max C_K 0`. -/
theorem enorm_K_le_one_add {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K)
    {y : Pos d} (hy : y ≠ 0) :
    ‖K y‖ₑ ≤ ENNReal.ofReal (max CK 0) * ENNReal.ofReal (1 + ‖y‖ ^ (-(1 + s))) := by
  refine (KineticRiesz.Impl.LaneA.ForceC1.enorm_kernel_le hKb hy).trans ?_
  have hn : 0 ≤ ‖y‖ ^ (-(1 + s)) := Real.rpow_nonneg (norm_nonneg _) _
  have hC : 0 ≤ max CK 0 := le_max_right _ _
  rw [← ENNReal.ofReal_mul hC, mul_add, mul_one, ENNReal.ofReal_add (by positivity)
    (mul_nonneg hC hn), add_comm]
  refine add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _)) ?_
  refine (indicator_le_self' (fun _ _ => by simp) y).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

/-- `{q | q.1 = x}` is Lebesgue-null in phase space. -/
theorem ae_fst_ne (hd : 1 ≤ d) (x : Pos d) : ∀ᵐ q : Phase d, q.1 ≠ x := by
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ae_iff]
  have h : {a : Phase d | ¬a.1 ≠ x} = ({x} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) := by
    ext q; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- `|F_t(x)| ≤ C`, uniformly in `t ∈ [0,T]` and `x`, as an `ℝ≥0∞` bound. -/
theorem enorm_force_le (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ‖vlasovForce K (f t) x‖ₑ ≤ ENNReal.ofReal B := by
  obtain ⟨C₁, hC₁, h₁⟩ := repeat_weight_total hd hK2 hs hKb hr hw hsol hZ (α := 1 + s)
    (by linarith) (KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr)
  refine ⟨max CK 0 * C₁, mul_nonneg (le_max_right _ _) hC₁, fun t ht x => ?_⟩
  calc ‖vlasovForce K (f t) x‖ₑ
      ≤ ∫⁻ q, ‖f t q • K (x - q.1)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ q, ENNReal.ofReal (max CK 0) *
          (ENNReal.ofReal (1 + ‖x - q.1‖ ^ (-(1 + s))) * ENNReal.ofReal (f t q)) := by
        refine lintegral_mono_ae ((ae_fst_ne (by omega) x).mono fun q hq => ?_)
        rw [enorm_smul, Real.enorm_of_nonneg (hsol.nonneg t ht q), ← mul_assoc, mul_comm _
          (ENNReal.ofReal (f t q))]
        gcongr
        exact enorm_K_le_one_add hKb (sub_ne_zero.2 (Ne.symm hq))
    _ = ENNReal.ofReal (max CK 0) *
          ∫⁻ q, ENNReal.ofReal (1 + ‖x - q.1‖ ^ (-(1 + s))) * ENNReal.ofReal (f t q) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (max CK 0) * ENNReal.ofReal C₁ := by gcongr; exact h₁ t ht x
    _ = ENNReal.ofReal (max CK 0 * C₁) := (ENNReal.ofReal_mul (le_max_right _ _)).symm

/-- `(1 + A)^p ≤ 2^{p-1} (1 + A^p)` in `ℝ≥0∞`. -/
theorem one_add_rpow_le {A : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) :
    (1 + A) ^ p ≤ 2 ^ (p - 1) * (1 + A ^ p) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow 1 A hp
  rwa [ENNReal.one_rpow] at h

/-- Uniform `p`-moment of `L_t(x,·)` under `f_t`: `sup_{t,x} ∫ |K(x-y) - F_t(x)|^p f_t(y) dy ≤ C`
for `1 ≤ p`, `(1+s) p < d`. -/
theorem centered_kernel_moment (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {p : ℝ} (hp : 1 ≤ p)
    (hpd : (1 + s) * p < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ∂densAt f t ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB0, hB⟩ := enorm_force_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C₂, hC₂, h₂⟩ := repeat_weight_total hd hK2 hs hKb hr hw hsol hZ (α := (1 + s) * p)
    (by positivity) hpd
  set C3 : ℝ := max CK 0 + B with hC3
  have hC30 : 0 ≤ C3 := add_nonneg (le_max_right _ _) hB0
  refine ⟨C3 ^ p * 2 ^ (p - 1) * C₂, by positivity, fun t ht x => ?_⟩
  have hp0 : 0 ≤ p := by linarith
  -- pointwise bound off the null set `{y.1 = x}`
  have hpt : ∀ y : Phase d, y.1 ≠ x →
      ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ≤
        ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1)) *
          ENNReal.ofReal (1 + ‖x - y.1‖ ^ (-((1 + s) * p))) := by
    intro y hy
    set a : ℝ := ‖x - y.1‖ ^ (-(1 + s)) with ha
    have ha0 : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ≤ ENNReal.ofReal C3 * (1 + ENNReal.ofReal a) := by
      calc ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ
          ≤ ‖K (x - y.1)‖ₑ + ‖vlasovForce K (f t) x‖ₑ := enorm_sub_le
        _ ≤ ENNReal.ofReal (max CK 0) * ENNReal.ofReal (1 + a) + ENNReal.ofReal B :=
            add_le_add (enorm_K_le_one_add hKb (sub_ne_zero.2 (Ne.symm hy))) (hB t ht x)
        _ ≤ ENNReal.ofReal (max CK 0) * ENNReal.ofReal (1 + a) +
              ENNReal.ofReal B * ENNReal.ofReal (1 + a) := by
            gcongr
            exact le_mul_of_one_le_right (by simp) (by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
        _ = ENNReal.ofReal C3 * (1 + ENNReal.ofReal a) := by
            rw [← add_mul, ← ENNReal.ofReal_add (le_max_right _ _) hB0,
              ENNReal.ofReal_add zero_le_one ha0, ENNReal.ofReal_one]
    have hap : ENNReal.ofReal a ^ p = ENNReal.ofReal (‖x - y.1‖ ^ (-((1 + s) * p))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg ha0 hp0, ha, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    calc ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p
        ≤ (ENNReal.ofReal C3 * (1 + ENNReal.ofReal a)) ^ p := ENNReal.rpow_le_rpow h1 hp0
      _ = ENNReal.ofReal C3 ^ p * (1 + ENNReal.ofReal a) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0
      _ ≤ ENNReal.ofReal C3 ^ p * (2 ^ (p - 1) * (1 + ENNReal.ofReal a ^ p)) := by
          gcongr; exact one_add_rpow_le hp
      _ = ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1)) *
            ENNReal.ofReal (1 + ‖x - y.1‖ ^ (-((1 + s) * p))) := by
          rw [hap, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hC30 hp0,
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
          congr 2
          rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by linarith), ENNReal.ofReal_ofNat]
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hfm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc ∫⁻ y, ENNReal.ofReal (f t y) * ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p
      ≤ ∫⁻ y, ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1)) *
          (ENNReal.ofReal (1 + ‖x - y.1‖ ^ (-((1 + s) * p))) * ENNReal.ofReal (f t y)) := by
        refine lintegral_mono_ae ((ae_fst_ne (by omega) x).mono fun y hy => ?_)
        rw [mul_comm]
        exact (mul_le_mul' (hpt y hy) le_rfl).trans_eq (mul_assoc _ _ _)
    _ = ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1)) *
          ∫⁻ y, ENNReal.ofReal (1 + ‖x - y.1‖ ^ (-((1 + s) * p))) * ENNReal.ofReal (f t y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1)) * ENNReal.ofReal C₂ := by
        gcongr; exact h₂ t ht x
    _ = ENNReal.ofReal (C3 ^ p * 2 ^ (p - 1) * C₂) := (ENNReal.ofReal_mul (by positivity)).symm

/-- `‖v‖ₑ ≤ Σ_c ‖v_c‖ₑ` on `Pos d`. -/
theorem enorm_le_sum_coord (v : Pos d) : ‖v‖ₑ ≤ ∑ c : Fin d, ‖v c‖ₑ := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  conv_lhs => rw [← h]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [enorm_smul]
  have h1 : ‖EuclideanSpace.single c (1 : ℝ)‖ₑ = 1 := by
    rw [← ofReal_norm, EuclideanSpace.single, PiLp.norm_single]; simp
  simp [h1]

/-- `y ↦ L_t(x,y)` is `f_t`-integrable with mean zero (`∫ f_t = 1`, `F_t(x) = ∫ f_t K(x-·)`). -/
theorem centered_integrable_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      Integrable (fun y : Phase d => K (x - y.1) - vlasovForce K (f t) x) (densAt f t) ∧
      ∫ y, (K (x - y.1) - vlasovForce K (f t) x) ∂densAt f t = 0 := by
  obtain ⟨C, -, hC⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ (p := 1) le_rfl
    (by rw [mul_one]; exact KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr)
  intro t ht x
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hgm : Measurable fun y : Phase d => K (x - y.1) - vlasovForce K (f t) x :=
    (hKm.comp (measurable_const.sub measurable_fst)).sub_const _
  have hint : Integrable (fun y : Phase d => K (x - y.1) - vlasovForce K (f t) x) (densAt f t) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    have h := hC t ht x
    simp only [ENNReal.rpow_one] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hKint : Integrable (fun y : Phase d => K (x - y.1)) (densAt f t) := by
    refine (hint.add (integrable_const (vlasovForce K (f t) x))).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  refine ⟨hint, ?_⟩
  rw [integral_sub hKint (integrable_const _), integral_const, probReal_univ, one_smul]
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  have hF : ∫ y, K (x - y.1) ∂densAt f t = vlasovForce K (f t) x := by
    unfold densAt vlasovForce
    rw [integral_withDensity_eq_integral_toReal_smul hfm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [ENNReal.toReal_ofReal (hsol.nonneg t ht y)]
  rw [hF, sub_self]

/-- Centered field, `p`-th moment (eq:singlemoment, coordinatewise): for a fixed target `z` and any
source set `A` of independent `f_t`-distributed particles,
`E|Σ_{n∈A} L_t(z,z_n)|^p ≤ C |A|`, `1 ≤ p ≤ 2`, `(1+s) p < d`. -/
theorem centered_field_pmoment (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {p : ℝ} (hp : 1 ≤ p)
    (hp2 : p ≤ 2) (hpd : (1 + s) * p < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase d, ∀ (N : ℕ) (A : Finset (Fin N)),
      ∫⁻ Z, ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ ^ p ∂densAtN f t N ≤
        ENNReal.ofReal C * A.card := by
  obtain ⟨C₀, hC₀, hmom⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp hpd
  have hmz := centered_integrable_mean_zero hd hK2 hs hKb hr hw hf₀ hsol hZ
  have hp0 : 0 ≤ p := by linarith
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨(d : ℝ) ^ p * d * 2 ^ p * C₀, by positivity, fun t ht z N A => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  set g : Phase d → Pos d := fun y => K (z.1 - y.1) - vlasovForce K (f t) z.1 with hg
  have hgm : Measurable g := (hKm.comp (measurable_const.sub measurable_fst)).sub_const _
  have hcm : ∀ c : Fin d, Measurable fun v : Pos d => v c :=
    fun c => (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).continuous.measurable
  -- pointwise: coordinates and the power mean
  have hpt : ∀ Z : Config d N, ‖∑ n ∈ A, g (Z n)‖ₑ ^ p ≤
      (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ n ∈ A, (g (Z n)) c‖ₑ ^ p := by
    intro Z
    calc ‖∑ n ∈ A, g (Z n)‖ₑ ^ p ≤ (∑ c : Fin d, ‖(∑ n ∈ A, g (Z n)) c‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_le_sum_coord _) hp0
      _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (p - 1) *
            ∑ c : Fin d, ‖(∑ n ∈ A, g (Z n)) c‖ₑ ^ p :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp
      _ ≤ (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ n ∈ A, (g (Z n)) c‖ₑ ^ p := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hd1 (by linarith)) (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [WithLp.ofLp_sum, Finset.sum_apply]
  -- each coordinate: eq:singlemoment
  have hcoord : ∀ c : Fin d, ∫⁻ Z, ‖∑ n ∈ A, (g (Z n)) c‖ₑ ^ p ∂densAtN f t N ≤
      2 ^ p * (A.card * ENNReal.ofReal C₀) := by
    intro c
    have hsm := KineticRiesz.Impl.LaneB.LemStats.cond_singlemoment
      (fun _ : Fin N => densAt f t) A (fun n Z => (g (Z n)) c) p hp hp2
      (fun n _ => ((hcm c).comp (hgm.comp (measurable_pi_apply n))).aestronglyMeasurable)
      (fun n _ Z Z' hZZ _ => by simp only [hZZ])
      (fun n _ => ae_of_all _ fun Z => by
        simp only [Function.update_self]
        refine ⟨(EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).integrable_comp (hmz t ht z.1).1, ?_⟩
        have h := (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).integral_comp_comm (hmz t ht z.1).1
        simp only [hg] at h ⊢
        rw [show (∫ x, (K (z.1 - x.1) - vlasovForce K (f t) z.1) c ∂densAt f t) =
            ∫ x, (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ)
              (K (z.1 - x.1) - vlasovForce K (f t) z.1) ∂densAt f t from rfl, h,
          (hmz t ht z.1).2, map_zero])
    refine (show _ ≤ _ from hsm).trans ?_
    gcongr
    calc ∑ n ∈ A, ∫⁻ Z, ‖(g (Z n)) c‖ₑ ^ p ∂Measure.pi (fun _ : Fin N => densAt f t)
        ≤ ∑ _n ∈ A, ENNReal.ofReal C₀ := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine le_trans (le_of_eq ((measurePreserving_eval (fun _ : Fin N => densAt f t) n).lintegral_comp
            (f := fun y => ‖(g y) c‖ₑ ^ p) ((((hcm c).comp hgm).enorm).pow_const p))) ?_
          refine (lintegral_mono fun y => ?_).trans (hmom t ht z.1)
          exact ENNReal.rpow_le_rpow (PiLp.enorm_apply_le _ _) hp0
      _ = A.card * ENNReal.ofReal C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∫⁻ Z, ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ ^ p ∂densAtN f t N
      ≤ ∫⁻ Z, (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ n ∈ A, (g (Z n)) c‖ₑ ^ p ∂densAtN f t N :=
        lintegral_mono fun Z => hpt Z
    _ = (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ∫⁻ Z, ‖∑ n ∈ A, (g (Z n)) c‖ₑ ^ p ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.natCast_ne_top d))]
        congr 1
        refine lintegral_finsetSum' _ fun c _ => ?_
        exact ((Finset.measurable_sum A fun n _ =>
          (hcm c).comp (hgm.comp (measurable_pi_apply n))).enorm.pow_const p).aemeasurable
    _ ≤ (d : ℝ≥0∞) ^ p * ∑ _c : Fin d, 2 ^ p * (A.card * ENNReal.ofReal C₀) := by
        gcongr with c; exact hcoord c
    _ = ENNReal.ofReal ((d : ℝ) ^ p * d * 2 ^ p * C₀) * A.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        ring

/-- Centered field, `L¹` form (l.2153-2155 with the rate of eq:singlemoment):
`E|Σ_{n∈A} L_t(z,z_n)| ≤ C |A|^{1/p}`. -/
theorem centered_field_L1 (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {p : ℝ} (hp : 1 ≤ p)
    (hp2 : p ≤ 2) (hpd : (1 + s) * p < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase d, ∀ (N : ℕ) (A : Finset (Fin N)),
      ∫⁻ Z, ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ ∂densAtN f t N ≤
        ENNReal.ofReal (C * (A.card : ℝ) ^ p⁻¹) := by
  obtain ⟨C, hC, hmom⟩ := centered_field_pmoment hd hK2 hs hKb hr hw hf₀ hsol hZ hp hp2 hpd
  have hp0 : 0 < p := by linarith
  refine ⟨C ^ p⁻¹, by positivity, fun t ht z N A => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hGm : AEMeasurable (fun Z : Config d N =>
      ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ) (densAtN f t N) :=
    (Finset.measurable_sum A fun n _ => (hKm.comp (measurable_const.sub
      (measurable_fst.comp (measurable_pi_apply n)))).sub_const _).enorm.aemeasurable
  have hJ := lintegral_rpow_le_mass_mul hGm hp
  unfold densAtN at hJ hmom ⊢
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hJ
  have h2 := hJ.trans (hmom t ht z N A)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC] at h2
  calc ∫⁻ Z, ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ
        ∂(Measure.pi fun _ : Fin N => densAt f t)
      = ((∫⁻ Z, ‖∑ n ∈ A, (K (z.1 - (Z n).1) - vlasovForce K (f t) z.1)‖ₑ
          ∂(Measure.pi fun _ : Fin N => densAt f t)) ^ p) ^ p⁻¹ :=
        (ENNReal.rpow_rpow_inv hp0.ne' _).symm
    _ ≤ ENNReal.ofReal (C * A.card) ^ p⁻¹ := ENNReal.rpow_le_rpow h2 (by positivity)
    _ = ENNReal.ofReal (C ^ p⁻¹ * (A.card : ℝ) ^ p⁻¹) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow hC (Nat.cast_nonneg _)]

end KineticRiesz.Impl.LaneC.LemFieldderAux
