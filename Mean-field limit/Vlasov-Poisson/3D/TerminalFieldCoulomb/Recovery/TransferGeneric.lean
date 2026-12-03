import Mathlib
import TerminalFieldCoulomb.Recovery.Assembly
import TerminalFieldCoulomb.Recovery.SpaceExtension
import TerminalFieldCoulomb.Recovery.TransferPrep
import TerminalFieldCoulomb.Recovery.TransferEnergy
import TerminalFieldCoulomb.Recovery.TransferBound
import TerminalFieldCoulomb.Recovery.AcceptSlices
import TerminalFieldCoulomb.Recovery.ProductLint
import TerminalFieldCoulomb.Hierarchy.Acceptance
import TerminalFieldCoulomb.Hierarchy.AuxGlobal
import TerminalFieldCoulomb.Prescribed.Characteristic

/-!
# `rec_transfer_generic` (manuscript the corresponding source passage)

On `(Ω × ℝ, P ⊗ Unif[0,1])` with acceptance event `𝒜 = {ξ < acceptFactor(X₀)}` of
`acceptance_prep`, `E D_N^* ≤ C_T (R⁻¹ + N⁻¹ + aux error)` where `D_N^*` is the tagged squared
sup-error of the exact path to `Φ'(Z_i(0))` (`Φ'` any continuous reference map; the deterministic
characteristic `Φ⁰` is one). Given (as in the contract): `eq:auxpath` (the bound `ε` for the
auxiliary paths under `P[·|𝒜]`), the no-clip event `G` with `P[Gᶜ|𝒜] ≤ c_G N⁻⁸`, and agreement of
exact and auxiliary paths on `𝒜 ∩ G`. Proved here: `D_N^* ≤ C_T N (1 + sup H)` (`TransferBound`),
the rejected part (`lintegral_reject_le`, `energycond`, `acceptance_prep` (2)), the accepted part via
`eq:energycond` for `H²`, `acceptance_prep` (3), Cauchy–Schwarz on the clipping failure.
Assumptions beyond the contract: `0 < ν ≤ 1` (`energycond`, A21) and `R ≤ N` (`R/N ≤ 1`).
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence

section Setting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

theorem fullEnergy_nonneg (x v : Fin N → Space) : 0 ≤ fullEnergy N x v := by
  unfold fullEnergy
  have h1 : 0 ≤ ∑ i, ‖v i‖ ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
  have h2 : 0 ≤ ∑ i, tagPotential N x i := Finset.sum_nonneg fun i _ => tagPotential_nonneg x i
  positivity

theorem measurable_launchInit (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    Measurable[launchFiltration P X₀ V₀ W 0] (fun ω => (X₀ ω, V₀ ω)) :=
  Measurable.of_comap_le (le_sup_left.trans le_sup_left)

/-- Measurable energy at time zero. -/
theorem measurable_H0 (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    Measurable fun ω => pairEnergy coulombPotential N (X₀ ω, V₀ ω) :=
  (measurable_pairEnergy measurable_coulombPotential N).comp hL.1

/-- The mean squared tagged error `D_N^*` (as a function on `Ω`). -/
noncomputable def Dstar (T : ℝ) (Φ' : Phase → PathSpace T) (X V : ℝ≥0 → Ω → Fin N → Space)
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i))
    (X₀ V₀ : Ω → Fin N → Space) (ω : Ω) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V h ω i)
    (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2

theorem measurable_Dstar (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} {Φ' : Phase → PathSpace T}
    (hΦ : Continuous Φ') : Measurable (Dstar T Φ' X V hS.2.1 X₀ V₀) := by
  have hZm : ∀ i, Measurable fun ω => phase (X₀ ω i) (V₀ ω i) := fun i =>
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp hL.1)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp hL.1)))
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact (measurable_edist.comp ((measurable_particlePath hL hS T i).prodMk
    (hΦ.measurable.comp (hZm i)))).pow_const 2



theorem ofReal_pow_two_le (x : ℝ) : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := by
  rcases le_or_gt 0 x with h | h
  · rw [ENNReal.ofReal_pow h]
  · simp [ENNReal.ofReal_of_nonpos h.le]

/-- Pointwise version of the energy supremum, time `s`. -/
noncomputable def Hstar (T : ℝ) (X V : ℝ≥0 → Ω → Fin N → Space) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal
    (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω))

theorem Hstar_sq_le (T : ℝ) (X V : ℝ≥0 → Ω → Fin N → Space) (ω : Ω) :
    Hstar T X V ω ^ 2 ≤ ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal
      (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω) ^ 2) := by
  unfold Hstar
  rw [ENNReal.iSup₂_pow_of_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)]
  exact iSup₂_mono fun t _ => ofReal_pow_two_le _

variable {BX B0 : ℝ}

/-- `eq:energycond` + `D_N^* ≤ C_T N (1 + sup H)` on a level event `A ∈ ℱ₀` (first moment). -/
theorem level_first (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hf₀ : IsAdmissibleDatum f₀)
    (hN : 1 ≤ N) {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hBX0 : 0 ≤ BX) (hB00 : 0 ≤ B0)
    (hBX : ∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) (hB0 : ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0)
    {A : Set Ω} (hA : MeasurableSet[launchFiltration P X₀ V₀ W 0] A) :
    ∫⁻ ω in A, Dstar T Φ' X V hS.2.1 X₀ V₀ ω ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) *
        (1 + ENNReal.ofReal (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω))))
        ∂P := by
  have hAm : MeasurableSet A := (launchFiltration_le_ambient hL 0) _ hA
  have h1 := (frozen_energycond hL hN hν hν1 hT hS hA).1
  have hD := ae_D_le hL hf₀ hN hS hT hBX0 hB00 hBX hB0
  calc ∫⁻ ω in A, Dstar T Φ' X V hS.2.1 X₀ V₀ ω ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) *
          (1 + Hstar T X V ω) ∂P :=
        lintegral_mono_ae (ae_restrict_of_ae hD)
    _ = ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) *
          (∫⁻ ω in A, 1 ∂P + ∫⁻ ω in A, Hstar T X V ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
    _ ≤ ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) *
          (∫⁻ ω in A, 1 ∂P + ∫⁻ ω in A, ENNReal.ofReal
            (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω))) ∂P) :=
        mul_le_mul' le_rfl (add_le_add le_rfl h1)
    _ = _ := by
        rw [← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Second moment version. -/
theorem level_second (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hf₀ : IsAdmissibleDatum f₀)
    (hN : 1 ≤ N) {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hBX0 : 0 ≤ BX) (hB00 : 0 ≤ B0)
    (hBX : ∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) (hB0 : ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0)
    {A : Set Ω} (hA : MeasurableSet[launchFiltration P X₀ V₀ W 0] A) :
    ∫⁻ ω in A, Dstar T Φ' X V hS.2.1 X₀ V₀ ω ^ 2 ∂P ≤
      ∫⁻ ω in A, 2 * ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) ^ 2 *
        (1 + ENNReal.ofReal (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω) ^ 2)))
        ∂P := by
  have h2 := (frozen_energycond hL hN hν hν1 hT hS hA).2
  have hD := ae_D_le hL hf₀ hN hS hT hBX0 hB00 hBX hB0
  set c := ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) with hc
  have hpt : ∀ᵐ ω ∂P, Dstar T Φ' X V hS.2.1 X₀ V₀ ω ^ 2 ≤
      2 * c ^ 2 * (1 + Hstar T X V ω ^ 2) := by
    filter_upwards [hD] with ω h
    calc Dstar T Φ' X V hS.2.1 X₀ V₀ ω ^ 2 ≤ (c * (1 + Hstar T X V ω)) ^ 2 := by gcongr; exact h
      _ = c ^ 2 * (1 + Hstar T X V ω) ^ 2 := by rw [mul_pow]
      _ ≤ c ^ 2 * (2 * 1 ^ 2 + 2 * Hstar T X V ω ^ 2) := by
          gcongr; exact sq_add_le _ _
      _ = 2 * c ^ 2 * (1 + Hstar T X V ω ^ 2) := by ring
  have hcne : 2 * c ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc ∫⁻ ω in A, Dstar T Φ' X V hS.2.1 X₀ V₀ ω ^ 2 ∂P
      ≤ ∫⁻ ω in A, 2 * c ^ 2 * (1 + Hstar T X V ω ^ 2) ∂P := lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = 2 * c ^ 2 * (∫⁻ ω in A, 1 ∂P + ∫⁻ ω in A, Hstar T X V ω ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ hcne, lintegral_add_left measurable_const]
    _ ≤ 2 * c ^ 2 * (∫⁻ ω in A, 1 ∂P + ∫⁻ ω in A, ENNReal.ofReal
            (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω) ^ 2)) ∂P) :=
        mul_le_mul' le_rfl (add_le_add le_rfl
          ((lintegral_mono fun ω => Hstar_sq_le T X V ω).trans h2))
    _ = _ := by
        rw [← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ hcne]


theorem energyCondConst_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ energyCondConst T := by
  unfold energyCondConst; positivity

/-- Level events of the acceptance factor belong to `ℱ₀`. -/
theorem measurableSet_level (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    {a : (Fin N → Space) → ℝ} (ha : Measurable a) (u : ℝ) :
    MeasurableSet[launchFiltration P X₀ V₀ W 0] {ω | a (X₀ ω) ≤ u} := by
  have hm : Measurable[launchFiltration P X₀ V₀ W 0] fun ω => a (X₀ ω) :=
    ha.comp (measurable_fst.comp (measurable_launchInit hL))
  exact measurableSet_le hm measurable_const

theorem measurableSet_level_lt (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    {a : (Fin N → Space) → ℝ} (ha : Measurable a) (u : ℝ) :
    MeasurableSet[launchFiltration P X₀ V₀ W 0] {ω | u < a (X₀ ω)} := by
  have hm : Measurable[launchFiltration P X₀ V₀ W 0] fun ω => a (X₀ ω) :=
    ha.comp (measurable_fst.comp (measurable_launchInit hL))
  exact measurableSet_lt measurable_const hm

/-- **Rejected part** (the corresponding source passage): the contribution of the rejection event `{ξ ≥ a(X₀)}` of the
product extension to `E D_N^*`, in terms of the quantity bounded by `acceptance_prep` (2). -/
theorem reject_bound (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hf₀ : IsAdmissibleDatum f₀)
    (hN : 1 ≤ N) {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hΦ : Continuous Φ') (hBX0 : 0 ≤ BX) (hB00 : 0 ≤ B0)
    (hBX : ∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) (hB0 : ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0)
    {a : (Fin N → Space) → ℝ} (ha : Measurable a) :
    ∫⁻ ω', {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}.indicator
        (fun ω' => Dstar T Φ' X V hS.2.1 X₀ V₀ ω'.1) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      ENNReal.ofReal ((4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2) * (1 + energyCondConst T)) *
        ((N : ℝ≥0∞) * ∫⁻ ω' in {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2},
          ENNReal.ofReal (1 + fullEnergy N (X₀ ω'.1) (V₀ ω'.1))
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) := by
  have hU := isProbabilityMeasure_unif
  set c₁ : ℝ := 4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hcE := energyCondConst_nonneg hT
  have hH0m := measurable_H0 hL
  set Hh : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (N * c₁) *
    (1 + ENNReal.ofReal (energyCondConst T * (1 + pairEnergy coulombPotential N (X₀ ω, V₀ ω))))
    with hHh
  have hHhm : Measurable Hh := by
    refine measurable_const.mul (measurable_const.add (ENNReal.measurable_ofReal.comp ?_))
    exact measurable_const.mul (measurable_const.add hH0m)
  have hstep := lintegral_reject_le (P := P) (a := fun ω => a (X₀ ω))
    (ha.comp (measurable_fst.comp hL.1)) (G := Dstar T Φ' X V hS.2.1 X₀ V₀) (H := Hh)
    (measurable_Dstar hL hS hΦ).aemeasurable hHhm.aemeasurable fun u =>
      level_first hL hf₀ hN hν hν1 hS hT hBX0 hB00 hBX hB0 (measurableSet_level hL ha u)
  refine hstep.trans ?_
  have hSm : MeasurableSet {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2} :=
    measurableSet_le (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst))) measurable_snd
  have hpt : ∀ ω' : Ω × ℝ, Hh ω'.1 ≤ ENNReal.ofReal (c₁ * (1 + energyCondConst T)) *
      ((N : ℝ≥0∞) * ENNReal.ofReal (1 + fullEnergy N (X₀ ω'.1) (V₀ ω'.1))) := by
    intro ω'
    have he := fullEnergy_nonneg (N := N) (X₀ ω'.1) (V₀ ω'.1)
    have hH : pairEnergy coulombPotential N (X₀ ω'.1, V₀ ω'.1) =
        fullEnergy N (X₀ ω'.1) (V₀ ω'.1) := (fullEnergy_eq_pairEnergy _ _).symm
    simp only [hHh, hH]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    set e := fullEnergy N (X₀ ω'.1) (V₀ ω'.1)
    clear_value c₁
    have hl : ENNReal.ofReal (N * c₁) * (1 + ENNReal.ofReal (energyCondConst T * (1 + e))) =
        ENNReal.ofReal (N * c₁ * (1 + energyCondConst T * (1 + e))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hN0 hc₁0), ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_one]
    have hr : ENNReal.ofReal (c₁ * (1 + energyCondConst T)) *
        ((N : ℝ≥0∞) * ENNReal.ofReal (1 + e)) =
        ENNReal.ofReal (c₁ * (1 + energyCondConst T) * (N * (1 + e))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc₁0 (by positivity)), ENNReal.ofReal_mul hN0,
        ENNReal.ofReal_natCast]
    rw [hl, hr]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg (mul_nonneg hc₁0 hN0) he]
  rw [lintegral_indicator hSm]
  calc ∫⁻ ω' in {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}, Hh ω'.1 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))
        ≤ ∫⁻ ω' in {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}, ENNReal.ofReal (c₁ * (1 + energyCondConst T)) *
          ((N : ℝ≥0∞) * ENNReal.ofReal (1 + fullEnergy N (X₀ ω'.1) (V₀ ω'.1)))
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]


/-- **Second moment on the acceptance event** (uses `acceptance_prep` (3): `H_N(0) ≤ C₀ + R/N` on
acceptance, and `eq:energycond` for `H²`). -/
theorem accept_second_moment (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hf₀ : IsAdmissibleDatum f₀)
    (hN : 1 ≤ N) {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hΦ : Continuous Φ') (hBX0 : 0 ≤ BX) (hB00 : 0 ≤ B0)
    (hBX : ∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) (hB0 : ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0)
    {a : (Fin N → Space) → ℝ} (ha : Measurable a) {C₀ : ℝ}
    (hacc : ∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))), ω'.2 < a (X₀ ω'.1) →
      fullEnergy N (X₀ ω'.1) (V₀ ω'.1) ≤ C₀ + 1) :
    ∫⁻ ω', {ω' : Ω × ℝ | ω'.2 < a (X₀ ω'.1)}.indicator
        (fun ω' => Dstar T Φ' X V hS.2.1 X₀ V₀ ω'.1 ^ 2) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      ENNReal.ofReal ((N : ℝ) ^ 2 * (2 * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2) ^ 2 *
          (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2)))) *
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) {ω' : Ω × ℝ | ω'.2 < a (X₀ ω'.1)} := by
  have hU := isProbabilityMeasure_unif
  set c₁ : ℝ := 4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hcE := energyCondConst_nonneg hT
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set Kc : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ 2 * (2 * c₁ ^ 2 *
          (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2)))) with hKc
  have hae0 := ae_of_accept (P := P) (a := fun ω => a (X₀ ω))
    (p := fun ω => fullEnergy N (X₀ ω) (V₀ ω) ≤ C₀ + 1) hacc
  have hSm : MeasurableSet {ω' : Ω × ℝ | ω'.2 < a (X₀ ω'.1)} :=
    measurableSet_lt measurable_snd (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst)))
  have hlev := lintegral_accept_le (P := P) (a := fun ω => a (X₀ ω))
    (ha.comp (measurable_fst.comp hL.1)) (G := fun ω => Dstar T Φ' X V hS.2.1 X₀ V₀ ω ^ 2)
    (H := fun _ => Kc) ((measurable_Dstar hL hS hΦ).pow_const 2).aemeasurable
    aemeasurable_const (by
      have hu0 : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ u := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hu.1
      filter_upwards [hu0] with u hu
      have h1 := level_second hL hf₀ hN hν hν1 hS hT hBX0 hB00 hBX hB0
        (measurableSet_level_lt hL ha u)
      refine h1.trans ?_
      have hmA : MeasurableSet {ω | u < a (X₀ ω)} :=
        measurableSet_lt measurable_const (ha.comp (measurable_fst.comp hL.1))
      refine lintegral_mono_ae ((ae_restrict_iff' hmA).2 ?_)
      filter_upwards [hae0] with ω hω hωA
      have hpos : 0 < a (X₀ ω) := lt_of_le_of_lt hu hωA
      have hH := hω hpos
      have hH' : pairEnergy coulombPotential N (X₀ ω, V₀ ω) = fullEnergy N (X₀ ω) (V₀ ω) :=
        (fullEnergy_eq_pairEnergy _ _).symm
      have he := fullEnergy_nonneg (N := N) (X₀ ω) (V₀ ω)
      rw [hH']
      have hsq : fullEnergy N (X₀ ω) (V₀ ω) ^ 2 ≤ (C₀ + 1) ^ 2 := pow_le_pow_left₀ he hH 2
      have hpt : ENNReal.ofReal (energyCondConst T * (1 + fullEnergy N (X₀ ω) (V₀ ω) ^ 2)) ≤
          ENNReal.ofReal (energyCondConst T * (1 + (C₀ + 1) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (by gcongr)
      have hKc' : Kc = 2 * ENNReal.ofReal ((N : ℝ) * c₁) ^ 2 *
          (1 + ENNReal.ofReal (energyCondConst T * (1 + (C₀ + 1) ^ 2))) := by
        rw [hKc, show (N : ℝ) ^ 2 * (2 * c₁ ^ 2 * (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2))) =
          ((N : ℝ) * c₁) ^ 2 * 2 * (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2)) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (mul_nonneg hN0 hc₁0), ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring
      rw [hKc']
      gcongr)
  refine hlev.trans_eq ?_
  exact lintegral_indicator_const hSm Kc


omit [IsProbabilityMeasure P] in
/-- Cauchy–Schwarz on `A ∩ B`. -/
theorem lintegral_inter_le_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : Set α}
    (_hA : MeasurableSet A) (hB : MeasurableSet B) {D : α → ℝ≥0∞} (hD : Measurable D) :
    ∫⁻ x in A ∩ B, D x ∂μ ≤ (μ (A ∩ B)) ^ (1 / 2 : ℝ) * (∫⁻ x in A, D x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) Real.HolderConjugate.two_two
    (f := B.indicator 1) (g := D) (measurable_one.indicator hB).aemeasurable hD.aemeasurable
  have e1 : ∫⁻ x in A ∩ B, D x ∂μ = ∫⁻ x, (B.indicator (1 : α → ℝ≥0∞) * D) x ∂(μ.restrict A) := by
    rw [inter_comm, ← Measure.restrict_restrict hB, ← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
  have e2 : ∫⁻ x, (B.indicator (1 : α → ℝ≥0∞)) x ^ (2 : ℝ) ∂(μ.restrict A) = μ (A ∩ B) := by
    have : ∀ x, (B.indicator (1 : α → ℝ≥0∞)) x ^ (2 : ℝ) = B.indicator 1 x := fun x => by
      by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
    simp_rw [this]
    rw [lintegral_indicator_one hB, Measure.restrict_apply hB, inter_comm]
  rw [e1]
  rw [e2] at h
  simp only [ENNReal.rpow_two] at h
  exact h

/-- A conditional bound `μ[·|A] B ≤ q` bounds the joint mass. -/
theorem measure_inter_le_of_cond {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A B : Set α} (hA : MeasurableSet A) {q : ℝ≥0∞}
    (h : μ[|A] B ≤ q) : μ (A ∩ B) ≤ μ A * q := by
  by_cases h0 : μ A = 0
  · rw [measure_mono_null inter_subset_left h0, h0]; simp
  · rw [cond_apply hA] at h
    calc μ (A ∩ B) = μ A * ((μ A)⁻¹ * μ (A ∩ B)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
      _ ≤ μ A * q := mul_le_mul_right h _

/-- A conditional integral bound gives the joint one. -/
theorem lintegral_le_of_cond {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A : Set α} (f : α → ℝ≥0∞) {q : ℝ≥0∞}
    (h : ∫⁻ x, f x ∂(μ[|A]) ≤ q) : ∫⁻ x in A, f x ∂μ ≤ q := by
  by_cases h0 : μ A = 0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  · rw [ProbabilityTheory.cond, lintegral_smul_measure] at h
    calc ∫⁻ x in A, f x ∂μ = μ A * ((μ A)⁻¹ • (∫⁻ x in A, f x ∂μ)) := by
          rw [smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
      _ ≤ 1 * q := by
          refine mul_le_mul' prob_le_one ?_
          simpa using h
      _ = q := one_mul q

end Setting


section Main

set_option maxHeartbeats 1600000 in
/-- **`rec_transfer_generic`** (manuscript the corresponding source passage). -/
theorem rec_transfer_generic {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} (hΦ : Continuous Φ') {cG : ℝ} (hcG : 0 ≤ cG) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ CT : ℝ, 0 ≤ CT ∧ ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, 1 ≤ N → ∀ R : ℝ, 0 < R → R ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), 0 < ν → ν ≤ 1 →
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
        ∀ (ε : ℝ), 0 ≤ ε → ∀ (Za : Fin N → Ω × ℝ → PathSpace T) (G : Set (Ω × ℝ)),
        MeasurableSet G →
        (∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
          ω'.2 < acceptFactor χ η R N (X₀ ω'.1) → ω' ∈ G →
            ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i) →
        ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
            (Φ' (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2
          ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ≤ ENNReal.ofReal ε →
        ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) Gᶜ ≤
          ENNReal.ofReal (cG / (N : ℝ) ^ 8) →
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (CT * (R⁻¹ + (N : ℝ)⁻¹ + ε)) := by
  obtain ⟨BX, B0, hBX0, hB00, hBX, hB0⟩ := exists_support_bounds hf₀ hΦ
  obtain ⟨L₀, hL₀⟩ := acceptance_prep hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨C, C₀, hC0, hCP⟩ := hL₀ L hLL₀
  set c₁ : ℝ := 4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hcE := energyCondConst_nonneg hT
  set K₀ : ℝ := 2 * c₁ ^ 2 * (1 + energyCondConst T * (1 + (C₀ + 1) ^ 2)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨c₁ * (1 + energyCondConst T) * C + 1 + Real.sqrt (cG * K₀), by positivity, ?_⟩
  intro η hη χ hχ N hN R hR hRN Ω _ P _ X₀ V₀ W X V ν hν hν1 hL hS ε hε Za G hG hag haux hclip
  have hU := isProbabilityMeasure_unif
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hP', hπ, hL', hsm, hξ, hind, hind2⟩ := enlarge_launch hL
  set P' : Measure (Ω × ℝ) := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hP'def
  set a : (Fin N → Space) → ℝ := acceptFactor χ η R N with hadef
  have ha : Measurable a := (contDiff_acceptFactor hη hL0 hχ hR hN).continuous.measurable
  set 𝒜 : Set (Ω × ℝ) := {ω' | ω'.2 < a (X₀ ω'.1)} with h𝒜
  have h𝒜m : MeasurableSet 𝒜 :=
    measurableSet_lt measurable_snd (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst)))
  have hGc : MeasurableSet Gᶜ := hG.compl
  obtain ⟨-, h2, h3⟩ := (hCP η hη χ hχ N hN R hR P' (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1)
    (fun i t ω' => W i t ω'.1) Prod.snd hL' hsm hξ hind2)
  have hDm := measurable_Dstar hL hS hΦ
  set D : Ω → ℝ≥0∞ := Dstar T Φ' X V hS.2.1 X₀ V₀ with hD
  have hDm' : Measurable fun ω' : Ω × ℝ => D ω'.1 := hDm.comp measurable_fst
  -- decomposition
  have hsplit : ∫⁻ ω, D ω ∂P =
      ∫⁻ ω', {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}.indicator (fun ω' => D ω'.1) ω' ∂P' +
      ∫⁻ ω', 𝒜.indicator (fun ω' => D ω'.1) ω' ∂P' := by
    have hSrej : MeasurableSet {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2} :=
      measurableSet_le (ha.comp (measurable_fst.comp (hL.1.comp measurable_fst))) measurable_snd
    rw [← lintegral_add_left (hDm'.indicator hSrej),
      ← lintegral_comp_fst_unif (P := P) D]
    refine lintegral_congr fun ω' => ?_
    by_cases hlt : ω'.2 < a (X₀ ω'.1)
    · have : ¬ a (X₀ ω'.1) ≤ ω'.2 := not_le.2 hlt
      simp [Set.indicator, h𝒜, hlt, this]
    · have : a (X₀ ω'.1) ≤ ω'.2 := not_lt.1 hlt
      simp [Set.indicator, h𝒜, hlt, this]
  -- rejected part
  have hrej := reject_bound hL hf₀ hN hν.le hν1 hS hT hΦ hBX0 hB00 hBX hB0 ha
  have hrej2 : ∫⁻ ω', {ω' : Ω × ℝ | a (X₀ ω'.1) ≤ ω'.2}.indicator (fun ω' => D ω'.1) ω' ∂P' ≤
      ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹)) := by
    refine hrej.trans ?_
    calc _ ≤ ENNReal.ofReal (c₁ * (1 + energyCondConst T)) * ENNReal.ofReal (C / R + C / N) :=
          mul_le_mul' le_rfl h2
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- accepted part
  have hRN1 : R / N ≤ 1 := (div_le_one hN0).2 hRN
  have hacc : ∀ᵐ ω' ∂P', ω'.2 < a (X₀ ω'.1) →
      fullEnergy N (X₀ ω'.1) (V₀ ω'.1) ≤ C₀ + 1 := by
    filter_upwards [h3] with ω' h hlt
    exact (h hlt).2.trans (by linarith)
  have h2nd := accept_second_moment hL hf₀ hN hν.le hν1 hS hT hΦ hBX0 hB00 hBX hB0 ha hacc
  rw [lintegral_indicator h𝒜m] at h2nd
  -- first part: aux path
  have hauxset := lintegral_le_of_cond _ haux
  set Daux : Ω × ℝ → ℝ≥0∞ := fun ω' => (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
    (Φ' (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2 with hDaux
  have hP𝒜1 : P' 𝒜 ≤ 1 := prob_le_one
  have hacc1 : ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' ≤ ENNReal.ofReal ε := by
    calc ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' = ∫⁻ ω' in 𝒜 ∩ G, Daux ω' ∂P' := by
          refine lintegral_congr_ae ((ae_restrict_iff' (h𝒜m.inter hG)).2 ?_)
          filter_upwards [hag] with ω' h hω'
          simp only [hD, Dstar, hDaux]
          simp only [h hω'.1 hω'.2]
      _ ≤ ∫⁻ ω' in 𝒜, Daux ω' ∂P' := lintegral_mono_set inter_subset_left
      _ ≤ _ := hauxset
  -- second part: clipping failure
  have hq := measure_inter_le_of_cond h𝒜m hclip
  have hcs := lintegral_inter_le_cs (μ := P') h𝒜m hGc hDm'
  have h2nd' : ∫⁻ ω' in 𝒜, D ω'.1 ^ 2 ∂P' ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * K₀) * P' 𝒜 := h2nd
  set q : ℝ≥0∞ := ENNReal.ofReal (cG / (N : ℝ) ^ 8) with hqdef
  set Kc : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ 2 * K₀) with hKcdef
  have hsq : Real.sqrt (cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀)) ≤ Real.sqrt (cG * K₀) * (N : ℝ)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow,
      show cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀) = cG * K₀ * ((N : ℝ) ^ 2 / (N : ℝ) ^ 8) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
    nlinarith [pow_pos hN0 4]
  have hacc2 : ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P' ≤
      ENNReal.ofReal (Real.sqrt (cG * K₀) * (N : ℝ)⁻¹) := by
    calc ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P'
        ≤ (P' (𝒜 ∩ Gᶜ)) ^ (1 / 2 : ℝ) * (∫⁻ ω' in 𝒜, D ω'.1 ^ 2 ∂P') ^ (1 / 2 : ℝ) := hcs
      _ ≤ (P' 𝒜 * q) ^ (1 / 2 : ℝ) * (Kc * P' 𝒜) ^ (1 / 2 : ℝ) := by
          gcongr
      _ ≤ q ^ (1 / 2 : ℝ) * Kc ^ (1 / 2 : ℝ) := by
          gcongr
          · exact (mul_le_mul_left hP𝒜1 q).trans_eq (one_mul q)
          · exact (mul_le_mul_right hP𝒜1 Kc).trans_eq (mul_one Kc)
      _ = (q * Kc) ^ (1 / 2 : ℝ) := (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
      _ = ENNReal.ofReal (Real.sqrt (cG / (N : ℝ) ^ 8 * ((N : ℝ) ^ 2 * K₀))) := by
          rw [hqdef, hKcdef, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsq
  -- assembly
  have hsplit2 : ∫⁻ ω', 𝒜.indicator (fun ω' => D ω'.1) ω' ∂P' =
      ∫⁻ ω' in 𝒜 ∩ G, D ω'.1 ∂P' + ∫⁻ ω' in 𝒜 ∩ Gᶜ, D ω'.1 ∂P' := by
    rw [lintegral_indicator h𝒜m, ← lintegral_inter_add_sdiff (fun ω' => D ω'.1) 𝒜 hG, Set.sdiff_eq]
  have hs0 : 0 ≤ Real.sqrt (cG * K₀) := Real.sqrt_nonneg _
  have hA0 : 0 ≤ c₁ * (1 + energyCondConst T) * C := by positivity
  calc ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
        (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P = ∫⁻ ω, D ω ∂P := rfl
    _ ≤ ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹)) +
        (ENNReal.ofReal ε + ENNReal.ofReal (Real.sqrt (cG * K₀) * (N : ℝ)⁻¹)) := by
        rw [hsplit, hsplit2]
        exact add_le_add hrej2 (add_le_add hacc1 hacc2)
    _ = ENNReal.ofReal (c₁ * (1 + energyCondConst T) * C * (R⁻¹ + (N : ℝ)⁻¹) + (ε +
          Real.sqrt (cG * K₀) * (N : ℝ)⁻¹)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hε (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hr : 0 ≤ R⁻¹ := by positivity
        have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
        nlinarith [mul_nonneg hA0 hε, mul_nonneg hs0 hr, mul_nonneg hs0 hε, mul_nonneg hA0 hr,
          mul_nonneg hA0 hn, mul_nonneg hs0 hn]

/-- `rec_transfer_generic` for the deterministic characteristic map `Φ⁰`. -/
theorem rec_transfer_generic_char {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ}
    (hT : 0 < T) {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ)
    {cG : ℝ} (hcG : 0 ≤ cG) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ CT : ℝ, 0 ≤ CT ∧ ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, 1 ≤ N → ∀ R : ℝ, 0 < R → R ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
        (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), 0 < ν → ν ≤ 1 →
        IsStandardLaunch P N f₀ X₀ V₀ W →
        ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
        ∀ (ε : ℝ), 0 ≤ ε → ∀ (Za : Fin N → Ω × ℝ → PathSpace T) (G : Set (Ω × ℝ)),
        MeasurableSet G →
        (∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
          ω'.2 < acceptFactor χ η R N (X₀ ω'.1) → ω' ∈ G →
            ∀ i, Za i ω' = particlePath T X V hS.2.1 ω'.1 i) →
        ∫⁻ ω', (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (Za i ω')
            (characteristicPath T f Φ hΦ (phase (X₀ ω'.1 i) (V₀ ω'.1 i))) ^ 2
          ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ≤ ENNReal.ofReal ε →
        ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) Gᶜ ≤
          ENNReal.ofReal (cG / (N : ℝ) ^ 8) →
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
            (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
          ENNReal.ofReal (CT * (R⁻¹ + (N : ℝ)⁻¹ + ε)) :=
  rec_transfer_generic hf₀ hT.le (Prescribed.continuous_characteristicPath hT.le hf hfs hΦ) hcG

end Main

end TerminalFieldCoulomb.Recovery

