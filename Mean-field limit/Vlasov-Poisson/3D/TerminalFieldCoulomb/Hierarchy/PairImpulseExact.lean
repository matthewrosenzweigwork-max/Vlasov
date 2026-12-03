import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaLimitOrdinary
import TerminalFieldCoulomb.Hierarchy.NormFluxBridge
import TerminalFieldCoulomb.Comparison.Instances

/-!
# `pair_impulse` for the exact auxiliary law (eq:pairimpulse, the corresponding source passage), direct-Hölder route

Source (the corresponding source passage): "direct Hölder on both labels gives, for distinct `i, j`,
`sup_{s≤T} E_aux[(1+|V_i|)|K_L(X_i-X_j)|] ≤ C_T(1+R)^{16}κ`. … The associated rank-one estimate
gives `sup_s E_aux|V_i|² ≤ C_T(1+R)^8`."

Route `pair_impulse#direct-holder`: the ordinary bound for the exact law
(`hier_zeta_limit_ordinary`, labels `(i, j)` resp. `i`) gives a density `H_k` of the law of the
labels with `‖P_k H_k‖_q ≤ 2B_*^k ordWeight(R, k)`; the law identity turns the expectation into
`∫ f H_k`; zero diagonal mass (`τ = ⊤` a.s., collision-free) lets the exact `g_L` (junk at `0`) be
replaced by its nonnegative clip; then `Comparison.pair_impulse_direct_holder` /
`Comparison.rank_one_second_moment`. `ordWeight(R,2) = (1+R)^{16}`, `ordWeight(R,1) ≤ 2^8(1+R)^8`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- `L^q` bound in `eLpNorm` form from the real-integral form. -/
theorem eLpNorm_le_ofReal_of_lq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {q M : ℝ} (hq : 0 < q) (hfm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x => ‖f x‖ ^ q) μ) (hbd : (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) ≤ M) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal M := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hq.le]
  have e : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [e, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbd

/-- The nonnegative clip `max g_L 0` of the local potential (agrees with `g_L` off `0`). -/
theorem potentialLocal_clip_facts {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) :
    Measurable (fun x => max (potentialLocal ψ a x) 0) ∧
      (∀ x, 0 ≤ max (potentialLocal ψ a x) 0) ∧
      ∀ x, x ≠ 0 → max (potentialLocal ψ a x) 0 = potentialLocal ψ a x :=
  ⟨(measurable_potentialLocal hψ ha).max measurable_const, fun _ => le_max_right _ _,
    fun _ hx => max_eq_left (hψ.potentialLocal_nonneg ha hx)⟩


theorem fin_two_pos_ne {Z : Fin 2 → Phase1} (h : (Z 0).1 ≠ (Z 1).1) :
    ∀ i i' : Fin 2, i ≠ i' → (Z i).1 - (Z i').1 ≠ 0 := by
  intro i i' hii'
  rw [sub_ne_zero]
  fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]

/-- **Direct Hölder on both labels at the exact potential** (the corresponding source passage): for a two-label density
`H` without mass on the position diagonal and with `‖P₂ H‖_q ≤ M` (`P₂` with the exact `g_L`),
`∫ (1 + |v₁|) |K_L(x₁ - x₂)| |H| ≤ C κ M`, `C = fluxConst · momConst` absolute. -/
theorem pairImpulse_lintegral_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) {q : ℝ} (hq : 4 ≤ q) (N : ℕ) {H : (Fin 2 → Phase1) → ℝ} (hHm : Measurable H)
    (hdiag : ∀ᵐ Z, (Z 0).1 = (Z 1).1 → H Z = 0) {M : ℝ}
    (hint : Integrable (fun Z => ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q))
    (hbd : (∫ Z, ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q) ^ (1 / q) ≤ M) :
    ∫⁻ Z, ENNReal.ofReal (1 + ‖(Z 0).2‖) * ‖kernelLocal ψ a ((Z 0).1 - (Z 1).1)‖ₑ * ‖H Z‖ₑ ≤
      ENNReal.ofReal (Comparison.fluxConst * Comparison.momConst * Comparison.kappa a q) *
        ENNReal.ofReal M := by
  obtain ⟨hGm, hG0, hGe⟩ := potentialLocal_clip_facts hψ ha
  set G' : Space → ℝ := fun x => max (potentialLocal ψ a x) 0 with hG'
  have hq1 : 1 < q := by linarith
  have hpq : (Real.conjExponent q).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq1).symm
  obtain ⟨hKm, hK⟩ := Comparison.kernelLocal_hyp hψ ha
  have h := Comparison.pair_impulse_direct_holder (N := N) hG0 hGm ha hpq hq (kernelLocal ψ a)
    hKm hK (liftP H) (measurable_liftP hHm)
  have hL : ∫⁻ Z, ENNReal.ofReal (1 + ‖(Z 0).2‖) * ‖kernelLocal ψ a ((Z 0).1 - (Z 1).1)‖ₑ *
      ‖H Z‖ₑ = ∫⁻ W : Fin 2 → Phase, ENNReal.ofReal (1 + ‖(W 0).vel‖) *
        ‖kernelLocal ψ a ((W 0).pos - (W 1).pos)‖ₑ * ‖liftP H W‖ₑ :=
    (measurePreserving_toPhaseN 2).lintegral_comp_emb (toPhaseN 2).measurableEmbedding
      (fun W : Fin 2 → Phase => ENNReal.ofReal (1 + ‖(W 0).vel‖) *
        ‖kernelLocal ψ a ((W 0).pos - (W 1).pos)‖ₑ * ‖liftP H W‖ₑ)
  have hR : eLpNorm (fun W : Fin 2 → Phase => Comparison.weightP N G' W * liftP H W)
      (ENNReal.ofReal q) volume =
      eLpNorm (fun Z => retWeight N G' Z * H Z) (ENNReal.ofReal q) volume :=
    (eLpNorm_comp_toPhaseN _ _).symm
  have hae : (fun Z => retWeight N G' Z * H Z) =ᵐ[volume]
      fun Z => retWeight N (potentialLocal ψ a) Z * H Z := by
    filter_upwards [hdiag] with Z hZ
    by_cases h0 : (Z 0).1 = (Z 1).1
    · simp [hZ h0]
    · rw [retWeight_congr_pairs fun i i' hii' => hGe _ (fin_two_pos_ne h0 i i' hii')]
  have hm : AEStronglyMeasurable (fun Z => retWeight N (potentialLocal ψ a) Z * H Z) volume :=
    (((Comparison.measurable_weightP (measurable_potentialLocal hψ ha)).comp
      (toPhaseN 2).measurable).mul hHm).aestronglyMeasurable
  rw [hL]
  refine h.trans (mul_le_mul' le_rfl ?_)
  rw [hR, eLpNorm_congr_ae hae]
  exact eLpNorm_le_ofReal_of_lq (by linarith) hm hint hbd


/-- **Rank-one estimate at the exact potential** (the corresponding source passage): for a one-label density `H` with
`‖P₁ H‖_q ≤ M`, `∫ |v|² |H| ≤ momConst · M`. -/
theorem rankOne_lintegral_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) {q : ℝ} (hq : 4 ≤ q) (N : ℕ) {H : (Fin 1 → Phase1) → ℝ} (hHm : Measurable H)
    {M : ℝ}
    (hint : Integrable (fun Z => ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q))
    (hbd : (∫ Z, ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q) ^ (1 / q) ≤ M) :
    ∫⁻ Z, ENNReal.ofReal (‖(Z 0).2‖ ^ 2) * ‖H Z‖ₑ ≤
      ENNReal.ofReal Comparison.momConst * ENNReal.ofReal M := by
  obtain ⟨hGm, hG0, -⟩ := potentialLocal_clip_facts hψ ha
  set G' : Space → ℝ := fun x => max (potentialLocal ψ a x) 0 with hG'
  have hq1 : 1 < q := by linarith
  have hpq : (Real.conjExponent q).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq1).symm
  have h := Comparison.rank_one_second_moment (N := N) hG0 hGm hpq hq (liftP H)
    (measurable_liftP hHm)
  have hL : ∫⁻ Z, ENNReal.ofReal (‖(Z 0).2‖ ^ 2) * ‖H Z‖ₑ =
      ∫⁻ W : Fin 1 → Phase, ENNReal.ofReal (‖(W 0).vel‖ ^ 2) * ‖liftP H W‖ₑ :=
    (measurePreserving_toPhaseN 1).lintegral_comp_emb (toPhaseN 1).measurableEmbedding
      (fun W : Fin 1 → Phase => ENNReal.ofReal (‖(W 0).vel‖ ^ 2) * ‖liftP H W‖ₑ)
  have hR : eLpNorm (fun W : Fin 1 → Phase => Comparison.weightP N G' W * liftP H W)
      (ENNReal.ofReal q) volume =
      eLpNorm (fun Z => retWeight N G' Z * H Z) (ENNReal.ofReal q) volume :=
    (eLpNorm_comp_toPhaseN _ _).symm
  have he : (fun Z => retWeight N G' Z * H Z) =
      fun Z => retWeight N (potentialLocal ψ a) Z * H Z := by
    funext Z
    rw [retWeight_congr_pairs fun i i' hii' => absurd (Subsingleton.elim i i') hii']
  have hm : AEStronglyMeasurable (fun Z => retWeight N (potentialLocal ψ a) Z * H Z) volume :=
    (((Comparison.measurable_weightP (measurable_potentialLocal hψ ha)).comp
      (toPhaseN 1).measurable).mul hHm).aestronglyMeasurable
  rw [hL]
  refine h.trans (mul_le_mul' le_rfl ?_)
  rw [hR, he]
  exact eLpNorm_le_ofReal_of_lq (by linarith) hm hint hbd

/-- Expectations of a function of `X` through a density of its law. -/
theorem lintegral_comp_of_law {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : Measurable X) {H : α → ℝ}
    (hHm : Measurable H) (hlaw : P.map X = μ.withDensity fun Z => ENNReal.ofReal (H Z))
    {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω) ∂P = ∫⁻ Z, ENNReal.ofReal (H Z) * F Z ∂μ := by
  rw [← lintegral_map hF hX, hlaw,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun Z => ENNReal.ofReal (H Z))
      (ENNReal.measurable_ofReal.comp hHm) hF]
  rfl

/-- A density of a law without mass on a measurable set vanishes a.e. on it. -/
theorem density_ae_zero_of_law {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : Measurable X) {H : α → ℝ}
    (hHm : Measurable H) (hH0 : ∀ Z, 0 ≤ H Z)
    (hlaw : P.map X = μ.withDensity fun Z => ENNReal.ofReal (H Z)) {D : Set α}
    (hD : MeasurableSet D) (hXD : ∀ᵐ ω ∂P, X ω ∉ D) :
    ∀ᵐ Z ∂μ, Z ∈ D → H Z = 0 := by
  have h0 : P.map X D = 0 := by
    rw [Measure.map_apply hX hD]
    exact measure_eq_zero_iff_ae_notMem.2 hXD
  rw [hlaw, withDensity_apply _ hD,
    lintegral_eq_zero_iff (f := fun Z => ENNReal.ofReal (H Z))
      (ENNReal.measurable_ofReal.comp hHm)] at h0
  filter_upwards [(ae_restrict_iff' hD).1 h0] with Z hZ hZD
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hZ hZD)) (hH0 Z)

/-- Integrability and the real bound from a `lintegral` bound. -/
theorem integrable_integral_le_of_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f P) {C : ℝ}
    (hC : 0 ≤ C) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal C) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ C := by
  refine ⟨⟨hfm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm]
    exact ENNReal.toReal_le_of_le_ofReal hC h


theorem injective_pairLabels {N : ℕ} {i j : Fin N} (hij : i ≠ j) : Injective ![i, j] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

theorem ordWeight_two (R : ℝ) : ordWeight R 2 = (1 + R) ^ 16 := by
  unfold ordWeight; norm_num

theorem ordWeight_one_le {R : ℝ} (hR : 0 ≤ R) : ordWeight R 1 ≤ 2 ^ 8 * (1 + R) ^ 8 := by
  unfold ordWeight
  norm_num
  calc (1 + 2 * R) ^ 8 ≤ (2 * (1 + R)) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    _ = 256 * (1 + R) ^ 8 := by ring

/-- **pair_impulse** (eq:pairimpulse and the rank-one second moment, the corresponding source passage), direct-Hölder
route. For the EXACT auxiliary system (hypotheses exactly those of `hier_zeta_limit_ordinary`):
for every `s ∈ [0, t]` (`t ≤ T`), distinct labels `i ≠ j`,
`E_aux[(1 + |V_i|)|K_L(X_i - X_j)|] ≤ C (1 + R)^{16} κ` and `E_aux|V_i|² ≤ C (1 + R)^8`,
`κ = a^{1 - 3/q}`, with `C` depending only on `f₀, φ, L, T, M_E, B_E` (through `B_*`). -/
theorem pair_impulse_exact {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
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
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
      (∀ i j : Fin N, i ≠ j → ∀ s ∈ Icc 0 t,
        Integrable (fun ω => (1 + ‖(Y s ω).2 i‖) *
          ‖kernelLocal ψ (a N) ((Y s ω).1 i - (Y s ω).1 j)‖) P ∧
        ∫ ω, (1 + ‖(Y s ω).2 i‖) * ‖kernelLocal ψ (a N) ((Y s ω).1 i - (Y s ω).1 j)‖ ∂P ≤
          C * (1 + Rs N) ^ 16 * Comparison.kappa (a N) (q N)) ∧
      (∀ i : Fin N, ∀ s ∈ Icc 0 t,
        Integrable (fun ω => ‖(Y s ω).2 i‖ ^ 2) P ∧
        ∫ ω, ‖(Y s ω).2 i‖ ^ 2 ∂P ≤ C * (1 + Rs N) ^ 8) := by
  obtain ⟨L₀, hL₀⟩ := hier_zeta_limit_ordinary.{u} hf₀ hφ
  refine ⟨L₀, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs, hBs, hord⟩ := hL₀ L hL hT ME BE hBE
  set C₁ := Comparison.fluxConst * Comparison.momConst * (2 * Bs ^ 2) with hC₁
  set C₂ := Comparison.momConst * (2 * Bs * 2 ^ 8) with hC₂
  have hmom : 0 ≤ Comparison.momConst := by linarith [Comparison.one_le_momConst]
  have hC₁0 : 0 ≤ C₁ := by have := Comparison.fluxConst_nonneg; positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨max C₁ C₂, hC₁0.trans (le_max_left _ _), fun q ν a Rs hq hν h1 => ?_⟩
  obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N2, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM
    BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT hqb => ?_⟩
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN)
  have hR0 : 0 ≤ Rs N := by linarith
  have hκ0 : 0 ≤ Comparison.kappa (a N) (q N) := Real.rpow_nonneg ha.le _
  have hO := hN0 N (le_of_max_le_left hN) hN1 P ℱ hW' hae hψ hξ ha hb hbpos hE hEM hBE₁ hη hη2
    hχ hχ2 hR hp hY₀ hY hτ hYU hlaw ht htT hqb
  have hYsm : ∀ s, Measurable (Y s) := fun s => (hY.adapted s).mono (ℱ.le s) le_rfl
  constructor
  · intro i j hij s hs
    let ι : Fin 2 ↪ Fin N := ⟨![i, j], injective_pairLabels hij⟩
    have h2N : 2 ≤ N := by simpa using Fintype.card_le_of_embedding ι
    obtain ⟨H, hHm, hH0, hlaw2, hint, hbd⟩ := hO 2 (by norm_num) h2N ι s hs
    have hX : Measurable fun ω (l : Fin 2) => ((Y s ω).1 (ι l), (Y s ω).2 (ι l)) :=
      (measurable_labelProj ι).comp (hYsm s)
    have hD : MeasurableSet {Z : Fin 2 → Phase1 | (Z 0).1 = (Z 1).1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hXD : ∀ᵐ ω ∂P, (fun (l : Fin 2) => ((Y s ω).1 (ι l), (Y s ω).2 (ι l))) ∉
        {Z : Fin 2 → Phase1 | (Z 0).1 = (Z 1).1} := by
      filter_upwards [hτ] with ω hω
      have := hYU ω s hs.1 (by rw [hω]; exact WithTop.coe_lt_top s)
      exact this i j hij
    have hdiag := density_ae_zero_of_law hX hHm hH0 hlaw2 hD hXD
    have hpi := pairImpulse_lintegral_le hψ ha hq4 N hHm hdiag hint hbd
    rw [ordWeight_two] at hpi
    have hFm : Measurable fun Z : Fin 2 → Phase1 =>
        ENNReal.ofReal (1 + ‖(Z 0).2‖) * ‖kernelLocal ψ (a N) ((Z 0).1 - (Z 1).1)‖ₑ := by
      have hK := (Comparison.kernelLocal_hyp hψ ha).1
      refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ?_
      exact (hK.comp (by fun_prop)).enorm
    have hE := lintegral_comp_of_law hX hHm hlaw2 hFm
    have hfm : AEStronglyMeasurable (fun ω => (1 + ‖(Y s ω).2 i‖) *
        ‖kernelLocal ψ (a N) ((Y s ω).1 i - (Y s ω).1 j)‖) P := by
      have hK := (Comparison.kernelLocal_hyp hψ ha).1
      have h1 : Measurable fun ω => (Y s ω).2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp (hYsm s))
      have h2 : Measurable fun ω => (Y s ω).1 i - (Y s ω).1 j :=
        ((measurable_pi_apply i).comp (measurable_fst.comp (hYsm s))).sub
          ((measurable_pi_apply j).comp (measurable_fst.comp (hYsm s)))
      exact ((measurable_const.add h1.norm).mul (hK.comp h2).norm).aestronglyMeasurable
    refine integrable_integral_le_of_lintegral (fun ω => by positivity) hfm
      (by positivity) ?_
    calc ∫⁻ ω, ENNReal.ofReal ((1 + ‖(Y s ω).2 i‖) *
          ‖kernelLocal ψ (a N) ((Y s ω).1 i - (Y s ω).1 j)‖) ∂P
        = ∫⁻ ω, ENNReal.ofReal (1 + ‖(Y s ω).2 i‖) *
          ‖kernelLocal ψ (a N) ((Y s ω).1 i - (Y s ω).1 j)‖ₑ ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ = ∫⁻ Z, ENNReal.ofReal (H Z) * (ENNReal.ofReal (1 + ‖(Z 0).2‖) *
          ‖kernelLocal ψ (a N) ((Z 0).1 - (Z 1).1)‖ₑ) := hE
      _ = ∫⁻ Z, ENNReal.ofReal (1 + ‖(Z 0).2‖) *
          ‖kernelLocal ψ (a N) ((Z 0).1 - (Z 1).1)‖ₑ * ‖H Z‖ₑ := by
          refine lintegral_congr fun Z => ?_
          rw [Real.enorm_of_nonneg (hH0 Z), mul_comm]
      _ ≤ _ := hpi
      _ = ENNReal.ofReal (C₁ * (1 + Rs N) ^ 16 * Comparison.kappa (a N) (q N)) := by
          rw [← ENNReal.ofReal_mul (by have := Comparison.fluxConst_nonneg; positivity)]
          congr 1
          rw [hC₁]; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
  · intro i s hs
    let ι : Fin 1 ↪ Fin N := ⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩
    obtain ⟨H, hHm, hH0, hlaw1, hint, hbd⟩ := hO 1 le_rfl hN1 ι s hs
    have hX : Measurable fun ω (l : Fin 1) => ((Y s ω).1 (ι l), (Y s ω).2 (ι l)) :=
      (measurable_labelProj ι).comp (hYsm s)
    have hro := rankOne_lintegral_le hψ ha hq4 N hHm hint hbd
    have hFm : Measurable fun Z : Fin 1 → Phase1 => ENNReal.ofReal (‖(Z 0).2‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hE := lintegral_comp_of_law hX hHm hlaw1 hFm
    have hfm : AEStronglyMeasurable (fun ω => ‖(Y s ω).2 i‖ ^ 2) P :=
      ((((measurable_pi_apply i).comp (measurable_snd.comp (hYsm s))).norm).pow_const 2
        ).aestronglyMeasurable
    refine integrable_integral_le_of_lintegral (fun ω => by positivity) hfm
      (by positivity) ?_
    calc ∫⁻ ω, ENNReal.ofReal (‖(Y s ω).2 i‖ ^ 2) ∂P
        = ∫⁻ Z, ENNReal.ofReal (H Z) * ENNReal.ofReal (‖(Z 0).2‖ ^ 2) := hE
      _ = ∫⁻ Z, ENNReal.ofReal (‖(Z 0).2‖ ^ 2) * ‖H Z‖ₑ := by
          refine lintegral_congr fun Z => ?_
          rw [Real.enorm_of_nonneg (hH0 Z), mul_comm]
      _ ≤ _ := hro
      _ = ENNReal.ofReal (Comparison.momConst * (2 * Bs ^ 1 * ordWeight (Rs N) 1)) :=
          (ENNReal.ofReal_mul hmom).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Comparison.momConst * (2 * Bs ^ 1 * ordWeight (Rs N) 1)
              ≤ Comparison.momConst * (2 * Bs ^ 1 * (2 ^ 8 * (1 + Rs N) ^ 8)) := by
                gcongr; exact ordWeight_one_le hR0
            _ = C₂ * (1 + Rs N) ^ 8 := by rw [hC₂]; ring
            _ ≤ max C₁ C₂ * (1 + Rs N) ^ 8 := by gcongr; exact le_max_right _ _

end TerminalFieldCoulomb.Hierarchy
