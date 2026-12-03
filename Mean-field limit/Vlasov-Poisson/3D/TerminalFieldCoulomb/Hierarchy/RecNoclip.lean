import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecNoclipInterp
import TerminalFieldCoulomb.Hierarchy.ParamConsumers
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists
import TerminalFieldCoulomb.Hierarchy.AuxModification
import TerminalFieldCoulomb.Hierarchy.RecLaunchPrepared

/-!
# No clipping (`rec_noclip`, eq:noclip; the corresponding source passage)

Source (the corresponding source passage): "On the bounded-energy event of Section 2, all particle speeds are at most
`C_T √N`, and all positions are in `B_{N²}` for large `N`. The field difference inside
eq:pointtail is Lipschitz in `x` with constant `C_T a^{-3}` and in `t` with constant
`C_T a^{-3}(1+√N)` there. … Apply eq:pointtail to each component on a deterministic space-time
mesh of gap at most `N^{-12}` in `[0,T]×[−N²,N²]³`. … Use the preceding time point and
monotonicity of `b` to conclude
`P_aux(∃ s ≤ T, i ≤ N : |(K_a*μ_s^x)(X_i(s)) − E(s,X_i(s))| > b(s)) = O_T(N^{-8})`.
… By uniqueness the exact and auxiliary paths with the accepted initial state and the same noise
agree throughout `[0,T]` on that event."

Pieces (in the order of advisory A85):
* bounded-energy event: `ae_prepared_launch` (a.s. acceptance and launch support),
  `exists_noColl_patch` (patch of the launch on its null non-collision-free set so that
  `aux_energy_tail_uniform_vpField` applies), `norm_vel_le_of_pairEnergy_lt` (speeds
  `≤ √(2NΛ)`);
* path regularity: `norm_fst_sub_le_of_isPathSolution` (positions are `V`-Lipschitz in time);
* interpolation and components → vector: `noClipOn_of_mesh` (file `RecNoclipInterp`);
* numerics: `sqrt_two_mul_le_mul`, `exp_neg_div_le_inv_pow` (energy failure `e^{−N/(2νT)} ≤
  N^{-8}`), `noclip_error_le` (interpolation error `≤ b(0)/2` from `a^{-3} ≤ N`);
* `rec_noclip_prob`: eq:noclip, `P(T ≥ τ or some clip on [0, T]) ≤ 2 N^{-8}` for all large `N`
  (the mesh union bound `rec_point_tail_mesh` contributes `N^{-8}`, the bounded-energy event
  `N^{-8}`);
* `rec_noclip`: both conclusions under one quantifier prefix; the path agreement on the good
  event (the corresponding source passage) is the registered `Recovery.ae_eqOn_exact_aux_of_noClip` (aux_dynamics_def drift
  agreement inside the identity ball plus pathwise uniqueness, wellposed_full) at `t₀ = T`.

The mollifier of the auxiliary system is the mollifier `ψ` of the mesh estimate (the registered
`rec_point_tail_mesh` allows two different mollifiers; here they coincide, as in the source).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Recovery

section Launch

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The prepared launch, almost surely** (the corresponding source passage, the corresponding source passage): its acceptance factor is positive and
every particle starts in `tsupport f₀`. -/
theorem ae_prepared_launch {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {η χ : ℝ → ℝ} {L R p : ℝ}
    (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N)
    {Y₀ : Ω → PS N} (hY₀ : Measurable Y₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∀ᵐ ω ∂P, 0 < acceptFactor χ η R N (Y₀ ω).1 ∧
      ∀ i, phase ((Y₀ ω).1 i) ((Y₀ ω).2 i) ∈ tsupport f₀ := by
  have hc := continuous_preparedDensityPS (p := p) hf₀ hη hL hχ hR hN
  set S : Set (PS N) := {y | preparedDensityPS χ η R p f₀ y ≤ 0} with hS
  have hSm : MeasurableSet S := measurableSet_le hc.measurable measurable_const
  have h0 : P.map Y₀ S = 0 := by
    rw [hlaw, withDensity_apply _ hSm]
    rw [setLIntegral_congr_fun hSm (g := fun _ => 0) fun y hy => ENNReal.ofReal_eq_zero.2 hy]
    simp
  rw [Measure.map_apply hY₀ hSm] at h0
  have hpos : ∀ᵐ ω ∂P, 0 < preparedDensityPS χ η R p f₀ (Y₀ ω) := by
    rw [ae_iff]
    simpa [hS, not_lt] using h0
  filter_upwards [hpos] with ω hω
  unfold preparedDensityPS at hω
  have hacc := (acceptFactor_mem (η := η) (R := R) hχ (Y₀ ω).1).1
  have hprod : (∏ i, f₀ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i))) ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  refine ⟨lt_of_le_of_ne hacc fun h => by rw [← h] at hω; simp at hω, fun i => ?_⟩
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ _))

end Launch

section Energy

variable {N : ℕ}

/-- **Speeds on the bounded-energy event** (the corresponding source passage): on the collision-free set, `H^a(y) < Λ` gives
`|vᵢ| ≤ √(2 N Λ)` for every `i`. -/
theorem norm_vel_le_of_pairEnergy_lt {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) (hN : 1 ≤ N) {y : PS N} (hy : y ∈ noColl N) {Λ : ℝ}
    (hH : pairEnergy (potentialLocal ψ a) N y < Λ) (i : Fin N) :
    ‖y.2 i‖ ≤ √(2 * N * Λ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold pairEnergy at hH
  have hpair : 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, potentialLocal ψ a (y.1 i - y.1 j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      hψ.potentialLocal_nonneg ha (sub_ne_zero.2 (hy i j (Finset.mem_Ioi.1 hj).ne))
  have hv : ‖y.2 i‖ ^ 2 / 2 ≤ ∑ k, ‖y.2 k‖ ^ 2 / 2 :=
    Finset.single_le_sum (f := fun k => ‖y.2 k‖ ^ 2 / 2) (fun k _ => by positivity)
      (Finset.mem_univ i)
  have h1 : (N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2) < Λ := by
    have := mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hN0.le)
    have := mul_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)) hpair
    linarith
  have h2 : ‖y.2 i‖ ^ 2 ≤ 2 * N * Λ := by
    rw [inv_mul_lt_iff₀ hN0] at h1; linarith
  exact Real.le_sqrt_of_sq_le h2

end Energy

section Path

variable {N : ℕ} {ν : ℝ}

/-- **Positions are Lipschitz in time** (the corresponding source passage): along a path solution of a drift whose
position part is the velocity (`(b s y).1 = y.2`), with additive noise in the velocities only,
`‖x(s) − x(t)‖ ≤ V |s − t|` on `[0, T]` when all speeds are `≤ V` there and `T` is below the
lifetime. -/
theorem norm_fst_sub_le_of_isPathSolution {b : ℝ → PS N → PS N} (hb : ∀ s y, (b s y).1 = y.2)
    {w : ℝ≥0 → Fin N × Fin 3 → ℝ} {y₀ : PS N} {τ : WithTop ℝ} {y : ℝ → PS N}
    (hy : HRS.IsPathSolution b (noiseVec N ν) w y₀ τ y) {T : ℝ} (hT : (T : WithTop ℝ) < τ)
    {V : ℝ} (hv : ∀ r ∈ Icc 0 T, ‖(y r).2‖ ≤ V) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖(y s).1 - (y t).1‖ ≤ V * |s - t| := by
  have hfst : ∀ s ∈ Icc 0 T, IntegrableOn (fun r => (y r).2) (Icc 0 s) ∧
      (y s).1 = y₀.1 + ∫ r in Icc 0 s, (y r).2 := by
    intro s hs
    obtain ⟨-, hint, heq⟩ := hy.2 s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) hT)
    have hint1 : IntegrableOn (fun r => (b r (y r)).1) (Icc 0 s) := hint.fst
    simp only [hb] at hint1
    refine ⟨hint1, ?_⟩
    have := congrArg Prod.fst heq
    simp only [Prod.fst_add, integral_noise_fst, add_zero] at this
    rw [fst_integral hint] at this
    simpa only [hb] using this
  have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, t ≤ s → ‖(y s).1 - (y t).1‖ ≤ V * |s - t| := by
    intro s hs t ht hts
    obtain ⟨hIs, hs'⟩ := hfst s hs
    obtain ⟨-, ht'⟩ := hfst t ht
    have hU : Icc 0 t ∪ Ioc t s = Icc 0 s := Icc_union_Ioc_eq_Icc ht.1 hts
    have hsplit : ∫ r in Icc 0 s, (y r).2 = (∫ r in Icc 0 t, (y r).2) + ∫ r in Ioc t s, (y r).2 := by
      rw [← hU]
      exact setIntegral_union (Set.disjoint_left.2 fun r h1 h2 => by
        exact absurd h1.2 (not_le.2 h2.1)) measurableSet_Ioc
        (hIs.mono_set (hU ▸ subset_union_left)) (hIs.mono_set (hU ▸ subset_union_right))
    rw [hs', ht', hsplit]
    have hbd : ∀ r ∈ Ioc t s, ‖(y r).2‖ ≤ V := fun r hr =>
      hv r ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩
    have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc t s)
      (by simp) hbd
    rw [Real.volume_real_Ioc_of_le hts] at hI
    have e : y₀.1 + ((∫ r in Icc 0 t, (y r).2) + ∫ r in Ioc t s, (y r).2) -
        (y₀.1 + ∫ r in Icc 0 t, (y r).2) = ∫ r in Ioc t s, (y r).2 := by abel
    rw [e, abs_of_nonneg (sub_nonneg.2 hts)]
    linarith
  intro s hs t ht
  rcases le_total t s with h | h
  · exact key s hs t ht h
  · rw [norm_sub_rev, abs_sub_comm]; exact key t ht s hs h

end Path

section Patch

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- **Patch of an a.s. collision-free launch** (A85; used to apply `aux_energy_tail_uniform`,
which needs a launch collision-free for every `ω`): on the null set where `Y₀ ∉ noColl` the
launch is replaced by `refPoint N` with lifetime `0`; the patched triple agrees with the original
one almost surely. -/
theorem exists_noColl_patch {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ᵐ ω ∂P, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∃ (Y₀' : Ω → PS N) (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      (∀ t : ℝ, Measurable[ℱ t] Y₀') ∧ (∀ ω, Y₀' ω ∈ noColl N) ∧
      HRS.IsAdditiveSDESolution P ℱ W b σ Y₀' τ' Y' ∧ (∀ᵐ ω ∂P, τ' ω = ⊤) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) ∧
      ∀ᵐ ω ∂P, Y₀' ω = Y₀ ω ∧ τ' ω = τ ω ∧ ∀ t, Y' t ω = Y t ω := by
  classical
  have hm : ∀ t : ℝ, MeasurableSet[ℱ t] {ω | Y₀ ω ∈ noColl N} := fun t =>
    hY₀ t (isOpen_noColl N).measurableSet
  refine ⟨fun ω => if Y₀ ω ∈ noColl N then Y₀ ω else refPoint N,
    fun ω => if Y₀ ω ∈ noColl N then τ ω else ((0 : ℝ) : WithTop ℝ),
    fun t ω => if Y₀ ω ∈ noColl N then Y t ω else refPoint N, fun t => ?_, fun ω => ?_,
    ⟨fun t => ?_, fun ω => ?_, fun ω t ht htτ => ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Measurable.ite (hm t) (hY₀ t) measurable_const
  · by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact refPoint_mem N
  · exact Measurable.ite (hm t) (hY.adapted t) measurable_const
  · by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte]; exact hY.init ω
    · simp only [h, ↓reduceIte]
  · by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢; exact hY.cont ω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hY.eq] with ω hω t ht htτ
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢; exact hω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hτ, hY₀U] with ω h1 h2
    simp [h2, h1]
  · filter_upwards [hYU] with ω hω t ht htτ
    by_cases h : Y₀ ω ∈ noColl N
    · simp only [h, ↓reduceIte] at htτ ⊢; exact hω t ht htτ
    · simp only [h, ↓reduceIte, WithTop.coe_lt_coe] at htτ; linarith
  · filter_upwards [hY₀U] with ω h
    simp [h]

end Patch

section Numerics

/-- `√(2NΛ) ≤ √(2|Λ| + 1) N` (speeds `≤ C_T √N ≤ C_T N`). -/
theorem sqrt_two_mul_le_mul {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ) :
    √(2 * N * Λ) ≤ √(2 * |Λ| + 1) * N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : 2 * N * Λ ≤ (2 * |Λ| + 1) * (N : ℝ) ^ 2 := by
    have h1 : Λ ≤ |Λ| := le_abs_self _
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [abs_nonneg Λ]
  calc √(2 * N * Λ) ≤ √((2 * |Λ| + 1) * (N : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = √(2 * |Λ| + 1) * N := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `e^{−N/(2T)} ≤ N^{-8}` once `N ≥ 9! (2T)⁹` (the energy-tail failure is `O(N^{-8})`). -/
theorem exp_neg_div_le_inv_pow {T : ℝ} (hT : 0 < T) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : (Nat.factorial 9 : ℝ) * (2 * T) ^ 9 ≤ N) :
    Real.exp (-((N : ℝ) / (2 * T))) ≤ 1 / (N : ℝ) ^ 8 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hx : 0 ≤ (N : ℝ) / (2 * T) := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx 9
  have h2 : (N : ℝ) ^ 8 ≤ ((N : ℝ) / (2 * T)) ^ 9 / (Nat.factorial 9 : ℝ) := by
    rw [div_pow, div_div, le_div_iff₀ (by positivity)]
    have : (N : ℝ) ^ 9 = (N : ℝ) ^ 8 * N := by ring
    rw [this]
    have h8 : (0 : ℝ) ≤ (N : ℝ) ^ 8 := by positivity
    calc (N : ℝ) ^ 8 * ((2 * T) ^ 9 * (Nat.factorial 9 : ℝ))
        = (N : ℝ) ^ 8 * ((Nat.factorial 9 : ℝ) * (2 * T) ^ 9) := by ring
      _ ≤ (N : ℝ) ^ 8 * N := mul_le_mul_of_nonneg_left hN h8
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (h2.trans h1)

/-- **The interpolation error is below `b(0)/2`** (the corresponding source passage: "`o(b(0))` since `a^{-3} ≤ N`"): with
`V ≤ c₁ N`, `1 ≤ N a³`, `a ≤ 1`, `R, m ≥ 1` and `N ≥ 2K + 1`,
`K = C_ψ (c₁ + 2) + 2 L_E + M_E`. -/
theorem noclip_error_le {N : ℕ} (hN1 : 1 ≤ N) {Cψ LE ME c₁ V a R m : ℝ} (hC : 0 ≤ Cψ)
    (hLE : 0 ≤ LE) (hME : 0 ≤ ME) (hV0 : 0 ≤ V) (hV : V ≤ c₁ * N) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hNa : 1 ≤ (N : ℝ) * a ^ 3) (hR : 1 ≤ R) (hm : 1 ≤ m)
    (hN : 2 * (Cψ * (c₁ + 2) + 2 * LE + ME) + 1 ≤ N) :
    (Cψ * (a ^ 3)⁻¹ * (V + √3) + LE * √3 + ME) * (1 / (N : ℝ) ^ 12) ≤ R * a * m ^ 3 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg _
  have ha3 : (a ^ 3)⁻¹ ≤ N := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hc₁ : 0 ≤ c₁ * N := hV0.trans hV
  have hK0 : 0 ≤ Cψ * (c₁ + 2) + 2 * LE + ME := by
    have : 0 ≤ c₁ := by
      by_contra h; have h' := not_le.1 h; nlinarith
    positivity
  set K := Cψ * (c₁ + 2) + 2 * LE + ME with hK
  -- the bracket is at most `K N²`
  have hbr : Cψ * (a ^ 3)⁻¹ * (V + √3) + LE * √3 + ME ≤ K * (N : ℝ) ^ 2 := by
    have e1 : V + √3 ≤ (c₁ + 2) * N := by nlinarith
    have e2 : (a ^ 3)⁻¹ * (V + √3) ≤ N * ((c₁ + 2) * N) :=
      mul_le_mul ha3 e1 (by positivity) hN0.le
    have e3 : Cψ * ((a ^ 3)⁻¹ * (V + √3)) ≤ Cψ * (N * ((c₁ + 2) * N)) :=
      mul_le_mul_of_nonneg_left e2 hC
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
    have e4 : LE * √3 ≤ 2 * LE * (N : ℝ) ^ 2 := by nlinarith
    have e5 : ME ≤ ME * (N : ℝ) ^ 2 := le_mul_of_one_le_right hME hN2
    calc Cψ * (a ^ 3)⁻¹ * (V + √3) + LE * √3 + ME
        = Cψ * ((a ^ 3)⁻¹ * (V + √3)) + LE * √3 + ME := by ring
      _ ≤ Cψ * (N * ((c₁ + 2) * N)) + 2 * LE * (N : ℝ) ^ 2 + ME * (N : ℝ) ^ 2 := by linarith
      _ = K * (N : ℝ) ^ 2 := by rw [hK]; ring
  -- `b(0)/2 ≥ 1/(2N)`
  have hb : 1 / (2 * (N : ℝ)) ≤ R * a * m ^ 3 / 2 := by
    have ha3' : a ^ 3 ≤ a := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le ha1) ha0.le
        _ = a := mul_one a
    have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm
    have h1 : 1 / (N : ℝ) ≤ a := by
      rw [div_le_iff₀ hN0]; nlinarith
    have h2 : a ≤ R * a * m ^ 3 := by
      have : a * 1 ≤ a * (R * m ^ 3) := mul_le_mul_of_nonneg_left (by nlinarith) ha0.le
      nlinarith
    rw [show 1 / (2 * (N : ℝ)) = (1 / N) / 2 by field_simp]
    linarith
  -- `K N² / N¹² ≤ 1/(2N)`
  have hfin : K * (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 12) ≤ 1 / (2 * (N : ℝ)) := by
    have hN9 : (N : ℝ) ≤ (N : ℝ) ^ 9 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 9 := pow_le_pow_right₀ hN1' (by norm_num)
    have h2K : 2 * K ≤ (N : ℝ) ^ 9 := by linarith
    have e : K * (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 12) = K / (N : ℝ) ^ 10 := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * K * N ≤ (N : ℝ) ^ 9 * N := mul_le_mul_of_nonneg_right h2K hN0.le
    nlinarith
  calc (Cψ * (a ^ 3)⁻¹ * (V + √3) + LE * √3 + ME) * (1 / (N : ℝ) ^ 12)
      ≤ K * (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_right hbr (by positivity)
    _ ≤ 1 / (2 * (N : ℝ)) := hfin
    _ ≤ R * a * m ^ 3 / 2 := hb

end Numerics

section Main

set_option maxHeartbeats 1600000 in
/-- **eq:noclip** (`rec_noclip`, the corresponding source passage). Under the standing setting of Section 2 (the
quantifier order of `rec_point_tail_mesh`: `L₀`, then `L`, then `A > 0` and `C_T ≥ 0` before the
noise intensity `ν` with the logarithmic window `liminf > C_T`), for all large `N`, for every
auxiliary system `eq:aux` (mollifier `ψ`, any clip profile, threshold `b = bParam A N ν_N`,
prescribed field `E = clampField 1 f T`) driven by a Brownian modification of its noise from a
prepared launch, the probability that the auxiliary path dies before `T` or the unclipped argument
`(K_a * μ_s^x)(X_i(s)) − E(s, X_i(s))` leaves the ball `|·| ≤ b(s)` at some `s ≤ T` and some `i` is
at most `2 N^{-8}`. -/
theorem rec_noclip_prob {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {T : ℝ} (hT : 0 < T) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ A : ℝ, 0 < A ∧
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ξ : ℝ → ℝ} (_hξ : IsClipProfile ξ)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ = volume.withDensity fun y =>
          ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
        P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn ψ (aParam N (ν N)) (bParam A N (ν N))
            (clampField 1 f T) N (fun s => Y s ω) T)} ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 8) := by
  obtain ⟨L₀, hL₀⟩ := rec_point_tail_mesh hf₀ hf hfs hψ hT
  -- the launch support radius
  obtain ⟨r₀, hr₀⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall (0 : Phase)
  set R₀ := max r₀ 0 with hR₀
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  have hsupp : ∀ x v : Space, phase x v ∈ tsupport f₀ → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀ := by
    intro x v h
    have h1 := hr₀ h
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖phase x v‖ ≤ R₀ := h1.trans (le_max_left _ _)
    exact ⟨(WithLp.norm_fst_le (x := phase x v)).trans h2,
      (WithLp.norm_snd_le (x := phase x v)).trans h2⟩
  -- field constants
  obtain ⟨CE, hCE0, hCE⟩ := aux_energy_tail_uniform_vpField.{0} hT.le hf hfs hT
  obtain ⟨LE, hLE0, hLE⟩ := coulombField_lipschitz_space hf hfs T
  obtain ⟨ME, hME0, hME⟩ := coulombField_lipschitz_time hT.le hf hfs
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_lipschitz_kernelSmooth_uniform hψ
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨A, hA0, C_T, hC_T, hmesh⟩ := hL₀ L ((le_max_left _ _).trans hL)
  obtain ⟨C_T', hC_T', hprep⟩ := prep_parameters A T
  refine ⟨A, hA0, max C_T C_T', le_max_of_le_left hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨c, hc, hwin'⟩ := hwin
  obtain ⟨N0, hN0⟩ := hmesh ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_left _ _) hc, hwin'⟩
  obtain ⟨hlim1, -, -, hbasic⟩ :=
    hprep ν hpos hν0 ⟨c, lt_of_le_of_lt (le_max_right _ _) hc, hwin'⟩
  have hΓ := tendsto_gammaN_atTop hpos hν0 (by linarith [le_max_left C_T C_T']) hwin'
  -- the energy level and the numeric constants
  set M₀ : ℝ := (1 + R₀ ^ 2 + L + 1) / 2 + 1 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set Λ : ℝ := tailLevel M₀ (3 / 2 + CE + 2 * 1) T with hΛ
  set c₁ : ℝ := √(2 * |Λ| + 1) with hc₁
  set K : ℝ := Cψ * (c₁ + 2) + 2 * LE + ME with hK
  have hall : ∀ᶠ N : ℕ in atTop, N0 ≤ N ∧ 1 ≤ N ∧
      (0 < aParam N (ν N) ∧ aParam N (ν N) < 1 ∧ aParam N (ν N) ≤ 2 / Real.exp 1 ∧ ν N ≤ 1 ∧
        1 ≤ mParam N (ν N) ∧ (4 : ℝ) ≤ qParam N (ν N)) ∧ 0 ≤ gammaN N (ν N) ∧
      (∀ s ∈ Icc (0 : ℝ) T, bParam A N (ν N) s ≤ 1) ∧
      (Nat.factorial 9 : ℝ) * (2 * T) ^ 9 ≤ N ∧ R₀ + T * c₁ ≤ N ∧ 2 * K + 1 ≤ N := by
    have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1, hbasic,
      hΓ.eventually (eventually_ge_atTop 0),
      eventually_bParam_le_one A T hA0.le hpos hν0 hlim1,
      hN.eventually (eventually_ge_atTop ((Nat.factorial 9 : ℝ) * (2 * T) ^ 9)),
      hN.eventually (eventually_ge_atTop (R₀ + T * c₁)),
      hN.eventually (eventually_ge_atTop (2 * K + 1))] with N h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hall
  refine ⟨N1, fun N hN => ?_⟩
  obtain ⟨hN0N, hN1', ⟨ha0, ha1, -, hν1, hm1, -⟩, hΓN, hb1, hNfac, hNpos, hNK⟩ := hN1 N hN
  intro Ω mΩ P _ ℱ W W' hW' hae ξ hξ η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y hY hτ hYU hlaw
  have hν : 0 < ν N := hpos N hN1'
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  set a := aParam N (ν N) with ha
  set b := bParam A N (ν N) with hbdef
  set R := RParam N (ν N) with hRdef
  set m := mParam N (ν N) with hmdef
  have hR1 : 1 ≤ R := by rw [hRdef, RParam]; exact Real.one_le_exp (by positivity)
  have hR0 : 0 < R := by linarith
  have hbc : Continuous b := continuous_bParam A N (ν N)
  have hbpos : ∀ s, 0 < b s := fun s => bParam_pos A s hN1' hν hν1
  -- the mesh bound
  obtain ⟨Tm, Xm, -, hTI, hTy, hXy, -, hMesh⟩ := hN0 N hN0N
  have hMB := hMesh P ℱ hW' hae hψ hξ hη hη2 hχ hχ2 hp hY₀ hY hτ hYU hlaw
  -- the bounded-energy event (aux_energy_tail)
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hlaunch := ae_prepared_launch (p := p) hf₀ hη hL0 hχ hR0 hN1' hY₀m hlaw
  have hY₀U : ∀ᵐ ω ∂P, Y₀ ω ∈ noColl N := by
    filter_upwards [hlaunch] with ω h using mem_noColl_of_accept hχ hR0 h.1
  have hYW' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  obtain ⟨Y₀', τ', Y', hY₀'m, hY₀'U, hY', hτ', hY'U, hagree⟩ :=
    exists_noColl_patch hY₀ hY₀U hYW' hτ hYU
  have hH₀ : ∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀' ω) ≤ M₀ := by
    filter_upwards [hagree, hlaunch] with ω h1 h2
    rw [h1.1]
    have hv : ∀ i, ‖(Y₀ ω).2 i‖ ≤ R₀ := fun i => (hsupp _ _ (h2.2 i)).2
    exact (pairEnergy_le_M0_of_accept_RParam hη hL0 hχ hN1' hν (y := Y₀ ω) hv h2.1).2 ψ hψ a
      (aParam_pos hN1' hν)
  have hmax : ∀ (τ'' : Ω → WithTop ℝ) (Y'' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W' (auxDrift ψ ξ a b (clampField 1 f T) N)
        (noiseVec N (ν N)) Y₀' τ'' Y'' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ'' ω → Y'' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ'' ω ≤ τ' ω := fun _ _ _ _ => by
    filter_upwards [hτ'] with ω h
    rw [h]; exact le_top
  have hEB := hCE 1 zero_le_one ψ ξ a b hψ hξ (aParam_pos hN1' hν) hbc hbpos hb1 M₀ hM₀0 P ℱ N
    W' hW' (by omega) (ν N) hν hν1 Y₀' hY₀'m hY₀'U hH₀ τ' Y' hY' hY'U hmax
  -- the good event
  set EB := {ω | τ' ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ' ω ∧
      tailLevel M₀ (3 / 2 + CE + 2 * 1) T ≤ pairEnergy (potentialLocal ψ a) N (Y' t ω)} with hEBd
  set MB := {ω | ∃ t ∈ Tm, ∃ x ∈ Xm, ∃ ℓ : Fin 3, b t / 4 <
      |(N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent ψ a x ℓ ((Y t ω).1 j) -
        coulombField f t x ℓ|} with hMBd
  have hpath := hY.isPathSolution
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn ψ a b
      (clampField 1 f T) N (fun s => Y s ω) T)} → ω ∈ EB ∪ MB := by
    filter_upwards [hagree, hτ, hYU, hpath, hlaunch] with ω hag hτω hYUω hpω hl
    intro hbad
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨hnE, hnM⟩ := hcon
    apply hbad
    have hτT : (T : WithTop ℝ) < τ ω := by rw [hτω]; exact WithTop.coe_lt_top _
    refine ⟨hτT, ?_⟩
    -- energy bound on `[0, T]`
    have hH : ∀ t ∈ Icc 0 T, pairEnergy (potentialLocal ψ a) N (Y t ω) < Λ := by
      intro t ht
      by_contra h
      apply hnE
      refine Or.inr ⟨t, ht, ?_, ?_⟩
      · rw [hag.2.1, hτω]; exact WithTop.coe_lt_top _
      · rw [hag.2.2 t]; exact not_lt.1 h
    set V : ℝ := √(2 * N * Λ) with hVd
    have hV0 : 0 ≤ V := Real.sqrt_nonneg _
    have hvel : ∀ r ∈ Icc 0 T, ‖(Y r ω).2‖ ≤ V := by
      intro r hr
      refine (pi_norm_le_iff_of_nonneg hV0).2 fun i => ?_
      have hrτ : (r : WithTop ℝ) < τ ω := by rw [hτω]; exact WithTop.coe_lt_top _
      exact norm_vel_le_of_pairEnergy_lt hψ (aParam_pos hN1' hν) hN1' (hYUω r hr.1 hrτ)
        (hH r hr) i
    have hlip := norm_fst_sub_le_of_isPathSolution (b := auxDrift ψ ξ a b (clampField 1 f T) N)
      (fun _ _ => rfl) hpω hτT hvel
    have hVN : V ≤ c₁ * N := sqrt_two_mul_le_mul hN1' Λ
    have hcube : ∀ s ∈ Icc 0 T, ∀ i k, |(Y s ω).1 i k| ≤ (N : ℝ) ^ 2 := by
      intro s hs i k
      have h0 : Y 0 ω = Y₀ ω := hY.init ω
      have h1 : ‖(Y s ω).1 i - (Y₀ ω).1 i‖ ≤ V * |s - 0| := by
        rw [← h0]
        exact (norm_le_pi_norm ((Y s ω).1 - (Y 0 ω).1) i).trans
          (hlip s hs 0 ⟨le_rfl, hT.le⟩)
      have h2 : ‖(Y₀ ω).1 i‖ ≤ R₀ := (hsupp _ _ (hl.2 i)).1
      have h3 : |(Y s ω).1 i k| ≤ ‖(Y s ω).1 i‖ := by
        have := PiLp.norm_apply_le ((Y s ω).1 i) k
        simpa [Real.norm_eq_abs] using this
      rw [sub_zero, abs_of_nonneg hs.1] at h1
      have h4 : ‖(Y s ω).1 i‖ ≤ R₀ + V * s := by
        have := norm_le_insert' ((Y s ω).1 i) ((Y₀ ω).1 i)
        linarith
      have h5 : V * s ≤ c₁ * N * T :=
        mul_le_mul hVN hs.2 hs.1 (hV0.trans hVN)
      have h6 : R₀ + c₁ * N * T ≤ (N : ℝ) ^ 2 := by
        have : (R₀ + T * c₁) * 1 ≤ (N : ℝ) * N := mul_le_mul hNpos hNr zero_le_one
          (by positivity)
        nlinarith
      linarith
    -- the mesh components
    have hmeshω : ∀ t ∈ Tm, ∀ x ∈ Xm, ∀ ℓ : Fin 3,
        |(N : ℝ)⁻¹ * ∑ j : Fin N, Potential.kernelComponent ψ a x ℓ ((Y t ω).1 j) -
          clampField 1 f T t x ℓ| ≤ b t / 4 := by
      intro t ht x hx ℓ
      rw [clampField_of_mem (hTI t ht), one_smul]
      by_contra h
      exact hnM ⟨t, ht, x, hx, ℓ, not_le.1 h⟩
    have hEx : ∀ s ∈ Icc 0 T, ∀ x x', ‖clampField 1 f T s x - clampField 1 f T s x'‖ ≤
        LE * ‖x - x'‖ := by
      intro s hs x x'
      rw [clampField_of_mem hs, clampField_of_mem hs, one_smul, one_smul]
      exact hLE s hs x x'
    have hEt : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x, ‖clampField 1 f T s x - clampField 1 f T t x‖ ≤
        ME * |s - t| := by
      intro s hs t ht x
      rw [clampField_of_mem hs, clampField_of_mem ht, one_smul, one_smul]
      exact hME s hs t ht x
    have hmono : MonotoneOn b (Icc 0 T) := fun s _ t _ hst => bParam_mono hA0.le hst hN1' hν hν1
    have herr : (Cψ * (a ^ 3)⁻¹ * (V + √3) + LE * √3 + ME) * (1 / (N : ℝ) ^ 12) ≤ b 0 / 2 := by
      have hb0 : b 0 = R * a * m ^ 3 := by
        simp only [hbdef, bParam, mul_zero, zero_mul, Real.exp_zero, mul_one]
        rfl
      rw [hb0]
      exact noclip_error_le hN1' hCψ0 hLE0 hME0 hV0 hVN (aParam_pos hN1' hν) ha1.le
        (one_le_natCast_mul_aParam_cube hN1' (ν N)) hR1 hm1 hNK
    exact noClipOn_of_mesh (by positivity) (hCψ a (aParam_pos hN1' hν)) hLE0 hEx hME0 hEt hmono
      hV0 hlip hcube (by positivity) hTI hTy hXy hmeshω herr
  calc P _ ≤ P (EB ∪ MB) := measure_mono_ae hsub
    _ ≤ P EB + P MB := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) + ENNReal.ofReal (1 / (N : ℝ) ^ 8) := by
      refine add_le_add (hEB.trans (ENNReal.ofReal_le_ofReal ?_)) hMB
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_div_le_inv_pow hT hN1' hNfac)
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith)
    _ = ENNReal.ofReal (2 / (N : ℝ) ^ 8) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf

set_option maxHeartbeats 1600000 in
/-- **`rec_noclip`** (eq:noclip and the path agreement, the corresponding source passage): the bound of
`rec_noclip_prob` (`O_T(N^{-8})`, here `≤ 2 N^{-8}` for all large `N`), and, on the good event
`{T < τ} ∩ {no clip on [0, T]}`, almost surely every exact solution of `eq:system` from the same
launch with the same noise (global and collision-free a.s.) agrees with the auxiliary path on
`[0, T]`. -/
theorem rec_noclip {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {T : ℝ} (hT : 0 < T) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ A : ℝ, 0 < A ∧
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ξ : ℝ → ℝ} (_hξ : IsClipProfile ξ)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aParam N (ν N)) (bParam A N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ = volume.withDensity fun y =>
          ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
        P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn ψ (aParam N (ν N)) (bParam A N (ν N))
            (clampField 1 f T) N (fun s => Y s ω) T)} ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 8) ∧
        ∀ (τe : Ω → WithTop ℝ) (Ye : ℝ → Ω → PS N),
          HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N (ν N)) Y₀ τe Ye →
          (∀ᵐ ω ∂P, τe ω = ⊤) →
          (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τe ω → Ye t ω ∈ noColl N) →
          ∀ᵐ ω ∂P, ((T : WithTop ℝ) < τ ω ∧ NoClipOn ψ (aParam N (ν N)) (bParam A N (ν N))
            (clampField 1 f T) N (fun s => Y s ω) T) →
            EqOn (fun s => Ye s ω) (fun s => Y s ω) (Icc 0 T) := by
  obtain ⟨L₀, hL₀⟩ := rec_noclip_prob hf₀ hf hfs hψ hT
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨A, hA0, C_T, hC_T, h⟩ := hL₀ L hL
  refine ⟨A, hA0, C_T, hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨N0, hN0⟩ := h ν hpos hν0 hwin
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hν0.eventually (Iic_mem_nhds one_pos))
  refine ⟨max N0 (max N2 1), fun N hN => ?_⟩
  intro Ω mΩ P _ ℱ W W' hW' hae ξ hξ η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y hY hτ hYU hlaw
  have hN1 : 1 ≤ N := le_of_max_le_right (le_of_max_le_right hN)
  have hν1 : ν N ≤ 1 := hN2 N (le_of_max_le_left (le_of_max_le_right hN))
  refine ⟨hN0 N (le_of_max_le_left hN) P ℱ hW' hae hξ hη hη2 hχ hχ2 hp hY₀ hY hτ hYU hlaw,
    fun τe Ye hYe hτe hYeU => ?_⟩
  have hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω := by
    filter_upwards [hae] with ω hω
    have : (fun t => W t ω) = fun t => W' t ω := funext fun t => (hω t).symm
    rw [this]; exact hW'.cont ω
  filter_upwards [Recovery.ae_eqOn_exact_aux_of_noClip hψ hξ hWc hYe hY hYeU hYU, hτe]
    with ω h hτω
  rintro ⟨hτT, hnc⟩
  exact h T hT.le (by rw [hτω]; exact WithTop.coe_lt_top _) hτT
    (fun s _ => bParam_pos A s hN1 (hpos N hN1) hν1) hnc

end Main

end TerminalFieldCoulomb.Hierarchy
