import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecAuxPathParticle
import TerminalFieldCoulomb.Hierarchy.PairImpulseExact
import TerminalFieldCoulomb.Hierarchy.RecLaunchPrepared
import TerminalFieldCoulomb.Hierarchy.RecNoclip
import TerminalFieldCoulomb.Hierarchy.ApproxField
import TerminalFieldCoulomb.Hierarchy.BarrierLargeN
import TerminalFieldCoulomb.Hierarchy.ParamConsumers
import TerminalFieldCoulomb.Prescribed.Characteristic

/-!
# The auxiliary path comparison (`rec_aux_path`, eq:auxpath, the corresponding source passage)

Source (the corresponding source passage): "Let `Z_i^0(s)` be the deterministic Vlasov characteristic from the same
initial position and velocity. … Taking the time supremum, then expectation, and applying Gronwall
yields `E_aux N⁻¹ ∑_i sup_{s≤T} |Z_i(s) − Z_i^0(s)|² ≤ C_T((1+R)^{16}κ + b(T)² + (1+R)^4√ν)`."
The DEPGRAPH contract: for any clip threshold `b(·) ≤ b(T)`, given eq:pairimpulse (reused at the corresponding source passage).

* `rec_aux_path`: the for the exact uncut auxiliary system with ANY continuous positive clip
  threshold `b ≤ b_T` on `[0, T]` and any `C¹` prescribed field with `|E| ≤ M_E`, `|D_xE| ≤ B_E`;
  eq:pairimpulse and the rank-one second moment are supplied by the registered
  `pair_impulse_exact` (its premises kept verbatim: the eq:ordinary `Tendsto` premise and
  `q b² ≤ ν` on `[0,T]`), collision-freeness is assumed only a.s. (patched by
  `recLaunch_lifetime_everywhere`), the a.s. launch bound comes from `ae_prepared_launch`
  (compact support of `f₀`), and the one-particle bound is `rec_aux_path_particle`
  (Itô, Doob L², Grönwall). `C` depends only on `f₀, φ, L, T, M_E, B_E`.
* `rec_aux_path_vp`: the specialisation to the VP field `clampField 1 f T`, the frozen characteristic
  flow `Φ`, and the parameters of `prep_parameters` (`a, q, R, b = bParam A`), in the order and
  with the premises of `rec_noclip` (`C` before `A`; every `A ≥ 0`). The eq:ordinary premise is
  discharged via `prep_parameters` (the corresponding source passage) and `tendsto_q_kappa_sq_div`; `q b² ≤ ν` on `[0,T]` via
  `budget_consequences`; `b(s) ≤ b(T)` via `bParam_mono`.
* helpers: `norm_sub_le_of_isC1SpaceField` (Lipschitz bound on `E`, the corresponding source passage),
  `isAdditiveSDESolution_of_ae_noise`, `rec_aux_path_algebra`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Prescribed

namespace TerminalFieldCoulomb.Hierarchy

universe u

/-- A `C¹` field with `‖D_xE‖ ≤ B` is `B`-Lipschitz in `x`. -/
theorem norm_sub_le_of_isC1SpaceField {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : ∀ t x, ‖DE t x‖ ≤ B) (s : ℝ) (x x' : Space) :
    ‖E s x - E s x'‖ ≤ B * ‖x - x'‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hE.hasFDerivAt s z).hasFDerivWithinAt) (fun z _ => hB s z) trivial trivial

/-- Changing the driving noise on a null set keeps a strong solution. -/
theorem isAdditiveSDESolution_of_ae_noise {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω) {drift : ℝ → PS N → PS N}
    {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W drift σ Y₀ τ Y) :
    HRS.IsAdditiveSDESolution P ℱ W' drift σ Y₀ τ Y := by
  refine ⟨hY.adapted, hY.init, hY.cont, ?_⟩
  filter_upwards [hY.eq, hae] with ω h1 h2 t ht htτ
  obtain ⟨hi, he⟩ := h1 t ht htτ
  refine ⟨hi, ?_⟩
  rw [he]
  simp [HRS.ofNNRealTime, h2]

/-- The deterministic combination: `e^{KT}((4b² + 6ν)T + 2(1+V)C₁(1+R)^{16}κT
+ √(96νT(2C₁(1+R)^8 + 2V²))) ≤ C((1+R)^{16}κ + b² + (1+R)^4√ν)`. -/
theorem rec_aux_path_algebra {K T ν R κ C₁ Vm bT : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) (hVm : 0 ≤ Vm) :
    Real.exp (K * T) * ((4 * bT ^ 2 + 6 * ν) * T + 2 * (1 + Vm) * (C₁ * (1 + R) ^ 16 * κ) * T +
      Real.sqrt (96 * ν * T * (2 * (C₁ * (1 + R) ^ 8) + 2 * Vm ^ 2))) ≤
    Real.exp (K * T) * (10 * T + 2 * (1 + Vm) * C₁ * T +
      Real.sqrt (96 * T * (2 * C₁ + 2 * Vm ^ 2))) *
      ((1 + R) ^ 16 * κ + bT ^ 2 + (1 + R) ^ 4 * Real.sqrt ν) := by
  rw [mul_assoc (Real.exp (K * T))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set X := (1 + R) ^ 16 * κ with hX
  set Z := (1 + R) ^ 4 * Real.sqrt ν with hZ
  set S := Real.sqrt (96 * T * (2 * C₁ + 2 * Vm ^ 2)) with hS
  have hX0 : 0 ≤ X := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have h1R : 1 ≤ (1 + R) ^ 4 := one_le_pow₀ (by linarith)
  have hsq : ν ≤ Real.sqrt ν := by
    have := Real.sqrt_le_sqrt hν1
    rw [Real.sqrt_one] at this
    calc ν = Real.sqrt ν * Real.sqrt ν := (Real.mul_self_sqrt hν).symm
      _ ≤ Real.sqrt ν * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hνZ : ν ≤ Z := hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1R)
  have hroot : Real.sqrt (96 * ν * T * (2 * (C₁ * (1 + R) ^ 8) + 2 * Vm ^ 2)) ≤ S * Z := by
    have h8 : (1 + R) ^ 8 = ((1 + R) ^ 4) ^ 2 := by ring
    have hle : 96 * ν * T * (2 * (C₁ * (1 + R) ^ 8) + 2 * Vm ^ 2) ≤
        (96 * T * (2 * C₁ + 2 * Vm ^ 2)) * (((1 + R) ^ 4) ^ 2 * ν) := by
      have h1R8 : 1 ≤ (1 + R) ^ 8 := one_le_pow₀ (by linarith)
      rw [← h8]
      have : 0 ≤ 96 * ν * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1R8 (by positivity : 0 ≤ 2 * Vm ^ 2 * (96 * ν * T))]
    calc _ ≤ Real.sqrt ((96 * T * (2 * C₁ + 2 * Vm ^ 2)) * (((1 + R) ^ 4) ^ 2 * ν)) :=
          Real.sqrt_le_sqrt hle
      _ = S * Z := by
          rw [Real.sqrt_mul (x := 96 * T * (2 * C₁ + 2 * Vm ^ 2)) (by positivity),
            Real.sqrt_mul (x := ((1 + R) ^ 4) ^ 2) (by positivity), Real.sqrt_sq (by positivity)]
  have hY0 : 0 ≤ bT ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hT hY0, mul_nonneg hT hZ0, mul_nonneg hT hX0, mul_nonneg hS0 hX0,
    mul_nonneg hS0 hY0, mul_nonneg (by positivity : 0 ≤ 2 * (1 + Vm) * C₁ * T) hY0,
    mul_nonneg (by positivity : 0 ≤ 2 * (1 + Vm) * C₁ * T) hZ0, mul_le_mul_of_nonneg_left hνZ hT]

/-- **rec_aux_path** (eq:auxpath, the corresponding source passage) for the exact auxiliary system, any clip threshold.
Hypotheses are those of `pair_impulse_exact` (the eq:ordinary premise is the `Tendsto` premise and
`q b² ≤ ν` on `[0,T]`), collision-freeness only almost surely, a bound `b ≤ b_T` on `[0, T]`, and
`‖D_xE‖ ≤ B_E` (the Lipschitz bound on `E`). Conclusion:
`E_aux N⁻¹ ∑_i sup_{s≤T} |Z_i(s) − Z_i^0(s)|² ≤ C((1+R)^{16}κ + b_T² + (1+R)^4√ν)`, with `Z^0` the
Vlasov characteristics of `E` from the same initial state and `C` depending only on
`f₀, φ, L, T, M_E, B_E` (chosen before the sequences, the threshold and `N`). -/
theorem rec_aux_path {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) (_hBE : ∀ t x, ‖DE t x‖ ≤ BE)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {bT : ℝ}, (∀ s ∈ Icc 0 T, b s ≤ bT) → (∀ s ∈ Icc 0 T, q N * b s ^ 2 ≤ ν N) →
      ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ s ∈ Icc 0 T,
          ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE.toIsLipSpaceField s (Y₀ ω)).1 i‖ ^ 2 +
            ‖(Y s ω).2 i - (recRefPath hE.toIsLipSpaceField s (Y₀ ω)).2 i‖ ^ 2) ∂P ≤
        ENNReal.ofReal (C * ((1 + Rs N) ^ 16 * Comparison.kappa (a N) (q N) + bT ^ 2 +
          (1 + Rs N) ^ 4 * Real.sqrt (ν N))) := by
  obtain ⟨L₀, hL₀⟩ := pair_impulse_exact.{u} hf₀ hφ
  obtain ⟨R₀, hR₀⟩ := hf₀.2.2.1.isBounded.exists_norm_le
  refine ⟨max L₀ 0, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨C₁, hC₁, hPI⟩ := hL₀ L (le_of_max_le_left hL) hT ME BE hBE
  set V₀ := max R₀ 0 with hV₀
  set ME' := max ME 0 with hME'
  set Vm := V₀ + ME' * T with hVm
  have hVm0 : 0 ≤ Vm := by positivity
  set C := Real.exp ((2 + BE) * T) * (10 * T + 2 * (1 + Vm) * C₁ * T +
    Real.sqrt (96 * T * (2 * C₁ + 2 * Vm ^ 2))) with hC
  refine ⟨C, by positivity, fun q ν a Rs hq hν h1 => ?_⟩
  obtain ⟨N0, hN0⟩ := hPI q ν a Rs hq hν h1
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hν
  refine ⟨max N0 N1, fun N hN hN1' Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM
    hBE' η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw bT hbT hqb => ?_⟩
  obtain ⟨hν0, hν1⟩ := hN1 N (le_of_max_le_right hN)
  obtain ⟨τ', hY', hτ', hYU', -⟩ := recLaunch_lifetime_everywhere hY hτ hYU
  obtain ⟨hpair, hmom⟩ := hN0 N (le_of_max_le_left hN) hN1' P ℱ hW' hae hψ hξ ha hb hbpos hE hEM
    hBE' hη hη2 hχ hχ2 hR hp hY₀ hY' hτ' hYU' hlaw hT.le le_rfl hqb
  have hYW := isAdditiveSDESolution_of_ae_noise hae hY
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hV : ∀ᵐ ω ∂P, ∀ j, ‖(Y₀ ω).2 j‖ ≤ V₀ := by
    filter_upwards [ae_prepared_launch hf₀ hη (le_of_max_le_right hL) hχ (by linarith) hN1' hY₀m
      hlaw] with ω hω j
    have h1 := hR₀ _ (hω.2 j)
    have h2 := norm_vel_le (phase ((Y₀ ω).1 j) ((Y₀ ω).2 j))
    simp only [vel_phase] at h2
    exact (h2.trans h1).trans (le_max_left _ _)
  have hEM' : ∀ s x, ‖E s x‖ ≤ ME' := fun s x => (hEM s x).trans (le_max_left _ _)
  have hκ0 : 0 ≤ Comparison.kappa (a N) (q N) := Real.rpow_nonneg ha.le _
  have hR0 : 0 ≤ Rs N := by linarith
  have hpart : ∀ i : Fin N, _ := fun i => rec_aux_path_particle hW' hψ hξ ha hb hbpos
    hE.toIsLipSpaceField hT.le hν0.le hBE (le_max_right ME 0) (le_max_right R₀ 0)
    (by positivity : 0 ≤ C₁ * (1 + Rs N) ^ 16 * Comparison.kappa (a N) (q N))
    (by positivity : 0 ≤ C₁ * (1 + Rs N) ^ 8) hEM'
    (fun s _ x x' => norm_sub_le_of_isC1SpaceField hE hBE' s x x') hbT hY₀ hYW hτ hV i
    (fun j hj s hs => hpair i j (fun h => hj h.symm) s hs) (fun s hs => hmom i s hs)
  have hN0' : (N : ℝ≥0∞) ≠ 0 := by simp; omega
  rw [lintegral_const_mul' _ _ (by simp; omega),
    lintegral_finsetSum' _ fun i _ => (hpart i).1]
  set B := Real.exp ((2 + BE) * T) * ((4 * bT ^ 2 + 6 * ν N) * T +
    2 * (1 + (V₀ + ME' * T)) * (C₁ * (1 + Rs N) ^ 16 * Comparison.kappa (a N) (q N)) * T +
    Real.sqrt (96 * ν N * T * (2 * (C₁ * (1 + Rs N) ^ 8) + 2 * (V₀ + ME' * T) ^ 2))) with hB
  calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ∫⁻ ω, ⨆ s ∈ Icc 0 T,
        ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE.toIsLipSpaceField s (Y₀ ω)).1 i‖ ^ 2 +
          ‖(Y s ω).2 i - (recRefPath hE.toIsLipSpaceField s (Y₀ ω)).2 i‖ ^ 2) ∂P
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ _i : Fin N, ENNReal.ofReal B := by
        gcongr with i
        exact (hpart i).2
    _ = ENNReal.ofReal B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hN0' (by simp), one_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (rec_aux_path_algebra hT.le hν0.le hν1 hR0 hκ0 hC₁ hVm0)

/-- **rec_aux_path for the Vlasov–Poisson field** (eq:auxpath, the corresponding source passage), on the same auxiliary
system, window, parameters (`a, m, q, b = bParam A, R`) and prepared-launch premises as
`rec_noclip` and `rec_point_tail_mesh`; `Z^0` is the frozen characteristic flow `Φ`. The constant
`C` is chosen before `A` (hence independent of the threshold), and the statement holds for every
`A ≥ 0`, so it can be combined with `rec_noclip` at its `A`. The eq:ordinary premise of
`pair_impulse` is discharged by `prep_parameters` (the corresponding source passage) through `tendsto_q_kappa_sq_div`, and
`q b² ≤ ν` on `[0, T]` by `budget_consequences`. -/
theorem rec_aux_path_vp {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A →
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
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ s ∈ Icc 0 T,
            ENNReal.ofReal (‖(Y s ω).1 i - (Φ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) s).pos‖ ^ 2 +
              ‖(Y s ω).2 i - (Φ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) s).vel‖ ^ 2) ∂P ≤
          ENNReal.ofReal (C * ((1 + RParam N (ν N)) ^ 16 *
            Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) + bParam A N (ν N) T ^ 2 +
            (1 + RParam N (ν N)) ^ 4 * Real.sqrt (ν N))) := by
  obtain ⟨DE, ME, BE, -, hBE0, hE, hEM, hBE, -, -, -⟩ := approx_field_convergence hT.le hf hfs
  obtain ⟨L₀, hL₀⟩ := rec_aux_path.{0} hf₀ hψ
  obtain ⟨-, -, hb', hΦb⟩ := exists_flow_eq hT.le hf hfs hΦ
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hL₀ L hL hT ME BE hBE0
  refine ⟨C, hC0, fun A hA => ?_⟩
  obtain ⟨C_T, hC_T, hprep⟩ := prep_parameters A T
  refine ⟨C_T, hC_T, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨hlim1, hlim2, hb3, hbasic⟩ := hprep ν hpos hν0 hwin
  obtain ⟨c, hc, hwin'⟩ := hwin
  have hΓ := tendsto_gammaN_atTop hpos hν0 (by linarith) hwin'
  have hqk := (tendsto_q_kappa_sq_div hpos hlim2 hb3).1
  have hbud := (budget_consequences A T hA hpos hν0 hlim1).2
  have hq4 : ∀ᶠ N in atTop, (4 : ℝ) ≤ (qParam N (ν N) : ℝ) :=
    Eventually.of_forall fun N => four_le_qParam
  have hνev : ∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1 := by
    filter_upwards [hbasic, eventually_ge_atTop 1] with N h hN using ⟨hpos N hN, h.2.2.2.1⟩
  obtain ⟨N0, hN0⟩ := hC (fun N => (qParam N (ν N) : ℝ)) ν (fun N => aParam N (ν N))
    (fun N => RParam N (ν N)) hq4 hνev hqk
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hbasic.and (hbud.and
    ((hΓ.eventually_ge_atTop 0).and (eventually_ge_atTop 1))))
  refine ⟨max N0 N1, fun N hN Ω mΩ P _ ℱ W W' hW' hae ξ hξ η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y
    hY hτ hYU hlaw => ?_⟩
  obtain ⟨⟨ha0, -, -, hν1, -, -⟩, hbudN, hΓN, hN1'⟩ := hN1 N (le_of_max_le_right hN)
  have hνN : 0 < ν N := hpos N hN1'
  have hR1 : 1 ≤ RParam N (ν N) := by unfold RParam; exact Real.one_le_exp (by positivity)
  have hqb : ∀ s ∈ Icc 0 T, (qParam N (ν N) : ℝ) * bParam A N (ν N) s ^ 2 ≤ ν N := fun s hs => by
    have := hbudN s hs
    rwa [div_le_one hνN] at this
  have hbT : ∀ s ∈ Icc 0 T, bParam A N (ν N) s ≤ bParam A N (ν N) T := fun s hs =>
    bParam_mono hA hs.2 hN1' hνN hν1
  have key := hN0 N (le_of_max_le_left hN) hN1' P ℱ hW' hae hψ hξ ha0
    (continuous_bParam A N (ν N)) (fun s => bParam_pos A s hN1' hνN hν1) hE hEM hBE hη hη2 hχ
    hχ2 hR1 hp hY₀ hY hτ hYU hlaw hbT hqb
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun ω => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hΦb _ s hs]
  rfl

end TerminalFieldCoulomb.Hierarchy
