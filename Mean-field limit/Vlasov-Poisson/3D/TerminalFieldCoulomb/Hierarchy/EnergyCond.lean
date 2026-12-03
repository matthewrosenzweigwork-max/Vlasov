import Mathlib
import HRS.Stochastic.QuadraticVariation
import TerminalFieldCoulomb.Hierarchy.EnergyWired

/-!
# Conditional energy moments for the full system (supporting estimate `energy_moments_full`,
`eq:energycond`, manuscript the corresponding source passage)

Source (the corresponding source passage). "For the full system we shall use, conditionally on the initial sample,
`E[sup_{s≤T} H(s) | Z(0)] ≤ C_T (1 + H(0))`, `E[sup_{s≤T} H(s)² | Z(0)] ≤ C_T (1 + H(0)²)`.
Indeed the stopped first moment is at most `H(0) + 3T` and Doob's square inequality bounds the
squared martingale maximum by `16νT(H(0)+3T)/N` in conditional expectation. Remove the stops by
Fatou."

Formal content (full system `eq:system`, `G = g`, `F = 0`, `0 ≤ ν ≤ 1`, `N ≥ 1`).
* `energycond`: with the explicit constant `C_T = energyCondConst T` (a closed formula in `T`
  alone, hence chosen before `Ω, P, W, N, ν` and the solution), for every strong global
  collision-free solution and every `ℱ₀`-measurable event `A` (in particular every event of
  `σ(Z(0)) ⊆ ℱ₀`): `∫_A sup_{[0,T]} H ≤ ∫_A C_T (1 + H(0))` and
  `∫_A sup_{[0,T]} H² ≤ ∫_A C_T (1 + H(0)²)` (lower Lebesgue integrals in `ℝ≥0∞`, so no
  integrability or measurability of the supremum is presupposed). This is the conditional
  statement given `ℱ₀`, which implies the one given `Z(0)`.
* `stopped_doob_bound`: the stopped bounds at one sublevel (the source's "stopped first moment"
  and "Doob's square inequality … in conditional expectation").

Proof (as in the source): the wired energy identity `energy_identity_system` up to the exit of
the sublevel `{H < n, |x| < n}`; Doob's `L²` inequality (`HRS.SimpleIntegrand.doob_L2_continuous`) for the
martingale `1_A M`; the Itô isometry on `A` (`M² - ⟨M⟩` is a martingale); `d⟨M⟩ ≤ 4νH/N`;
absorption; the sublevels exhaust each path on `[0,T]`; Fatou.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

variable {N : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

theorem iSup_Icc_enorm_ne_top {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    (⨆ t ∈ Icc (0 : ℝ) T, ‖f t‖ₑ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hf.abs.continuousOn
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top (iSup₂_le fun t ht => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hC ⟨t, ht, rfl⟩)

theorem abs_le_iSup_Icc_toReal {f : ℝ → ℝ} (hf : Continuous f) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t| ≤ (⨆ s ∈ Icc (0 : ℝ) T, ‖f s‖ₑ).toReal := by
  have h := le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ) T) => ‖f s‖ₑ) t ht
  have := ENNReal.toReal_mono (iSup_Icc_enorm_ne_top hf T) h
  simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using this

theorem measurable_coulombPotential : Measurable coulombPotential := by
  unfold coulombPotential; exact measurable_norm.inv

/-- **Stopped conditional Doob bound** at one sublevel `{H < M, |x| < R}`: with
`S = sup_{[0,T]} |M|` (`M` the martingale of `eq:energy`), `c = 4T + 1`,
`h = ∫_A H(0) + 3T P(A)`:
`∫_A S ≤ h + 4c P(A)`, `∫_A S² ≤ 8c h + 16 c² P(A)`, and `H(Y_t) ≤ H(0) + 3T + S` up to the
exit. -/
theorem stopped_doob_bound (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hH0 : IntegrableOn (fun ω => pairEnergy coulombPotential N (Y₀ ω)) A P) (M R : ℝ) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧ Integrable S P ∧
      Integrable (fun ω => S ω ^ 2) P ∧
      ∫ ω in A, S ω ∂P ≤ (∫ ω in A, pairEnergy coulombPotential N (Y₀ ω) ∂P) + 3 * T * P.real A +
        4 * (4 * T + 1) * P.real A ∧
      ∫ ω in A, S ω ^ 2 ∂P ≤ 8 * (4 * T + 1) * ((∫ ω in A, pairEnergy coulombPotential N (Y₀ ω) ∂P) +
        3 * T * P.real A) + 16 * (4 * T + 1) ^ 2 * P.real A ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
        (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO coulombPotential N M R) 0 ω →
        pairEnergy coulombPotential N (Y t ω) ≤ pairEnergy coulombPotential N (Y₀ ω) + 3 * T + S ω := by
  classical
  obtain ⟨Ψ, σ, hL2, -, hρY, hid, hvan, -, hqv⟩ :=
    energy_identity_system hW hN hν hT hY₀ hY hYU M R
  set H : PS N → ℝ := pairEnergy coulombPotential N with hHdef
  set I := HRS.itoIntegral P ℱ W Ψ with hIdef
  have hIc : ∀ ω, Continuous fun t => I t ω := HRS.continuous_itoIntegral P ℱ W Ψ
  have hIm : ∀ t, Measurable (I t) := fun t =>
    (HRS.adapted_itoIntegral P ℱ W Ψ t).mono (ℱ.le t) le_rfl
  set S : Ω → ℝ := fun ω => (⨆ t ∈ Icc (0 : ℝ) T, ‖I t ω‖ₑ).toReal with hSdef
  have hSm : Measurable S := (HRS.measurable_iSup_Icc_enorm hIm hIc T).ennreal_toReal
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => ENNReal.toReal_nonneg
  have hSL2 : MemLp S 2 P := by
    have h := HRS.memLp_two_iSup_itoIntegral hW hL2 T
    have e : (fun ω => ⨆ t ∈ Icc (0 : ℝ) T, |I t ω|) = S :=
      funext fun ω => HRS.iSup_Icc_abs_eq (hIc ω) T
    rw [← e]; exact h
  have hSi : Integrable S P := hSL2.integrable one_le_two
  have hS2i : Integrable (fun ω => S ω ^ 2) P := hSL2.integrable_sq
  have hH0m : Measurable fun ω => H (Y₀ ω) :=
    (measurable_pairEnergy measurable_coulombPotential N).comp ((hY₀ 0).mono (ℱ.le 0) le_rfl)
  have hH0nn : ∀ᵐ ω ∂P, 0 ≤ H (Y₀ ω) := by
    filter_upwards [hYU, hτ] with ω h1 h2
    have := h1 0 le_rfl (by rw [h2]; exact WithTop.coe_lt_top _)
    rw [hY.init] at this
    exact pairEnergy_nonneg (fun x _ => inv_nonneg.2 (norm_nonneg x)) this
  -- the pathwise bound up to the exit
  have hpath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO coulombPotential N M R) 0 ω →
      H (Y t ω) ≤ H (Y₀ ω) + 3 * T + S ω := by
    filter_upwards [hid, hτ] with ω h1 h2 t ht hte
    have e := h1 t ht (by rw [h2]; exact WithTop.coe_lt_top _) hte
    rw [e]
    have h3 : 3 * ν * t ≤ 3 * T := by nlinarith [ht.1, ht.2]
    have h4 : I t ω ≤ S ω := (le_abs_self _).trans (abs_le_iSup_Icc_toReal (hIc ω) ht)
    linarith
  -- the quadratic variation at `T`, pointwise
  set c : ℝ := 4 * T + 1 with hc
  have hcpos : 0 < c := by positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hqvT : ∀ᵐ ω ∂P, HRS.qvProcess Ψ T ω ≤ c * (H (Y₀ ω) + 3 * T + S ω) := by
    filter_upwards [hqv, hpath, hρY, hτ, hYU, (HRS.integrable_sq_of_isProgressiveL2 hL2 T).1,
      hH0nn] with ω hq hp hr h2 hU hint hH0
    have hB : ∀ s ∈ Icc 0 T, ∑ k, Ψ s ω k ^ 2 ≤ 4 * (H (Y₀ ω) + 3 * T + S ω) := by
      intro s hs
      have hsτ : (s : WithTop ℝ) < τ ω := by rw [h2]; exact WithTop.coe_lt_top _
      by_cases hsσ : (s : WithTop ℝ) ≤ σ ω
      · have hsU := hU s hs.1 hsτ
        have h1 := (hq s hs hsτ hsσ).1
        rw [← sum_sq_fderiv_pairEnergy_noise isPairPotential_full hν hsU] at h1
        have h2' := qv_le isPairPotential_full (fun x _ => inv_nonneg.2 (norm_nonneg x)) hN hν hsU
        have hHs := hp s hs ((hr s hs.1 hsτ).1 hsσ)
        have hHn : 0 ≤ H (Y s ω) := pairEnergy_nonneg (fun x _ => inv_nonneg.2 (norm_nonneg x)) hsU
        have h5 : 4 * ν * H (Y s ω) / N ≤ 4 * H (Y s ω) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      · have hz := hvan s ω (Or.inr (not_le.1 hsσ))
        simp only [hz, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        have := hS0 ω
        linarith
    have hmono := setIntegral_mono_on hint (integrableOn_const (C := 4 * (H (Y₀ ω) + 3 * T + S ω))
      (by simp)) measurableSet_Icc hB
    rw [setIntegral_const, Real.volume_real_Icc_of_le hT, smul_eq_mul, sub_zero] at hmono
    show (∫ s in Icc 0 T, ∑ k, Ψ s ω k ^ 2) ≤ _
    have hpos : 0 ≤ H (Y₀ ω) + 3 * T + S ω := by have := hS0 ω; linarith
    nlinarith
  -- Itô isometry on `A`: `∫_A I_T² = ∫_A ⟨I⟩_T`
  have hmart := HRS.martingale_itoIntegral_sq_sub hW hL2
  have hiso : ∫ ω in A, I T ω ^ 2 ∂P = ∫ ω in A, HRS.qvProcess Ψ T ω ∂P := by
    have h := hmart.setIntegral_eq hT hA
    have hI2 : Integrable (fun ω => I T ω ^ 2) P := (HRS.memLp_two_itoIntegral hW hL2 T).integrable_sq
    have hq : Integrable (HRS.qvProcess Ψ T) P := HRS.integrable_qvProcess hL2 T
    simp only [HRS.itoIntegral_of_nonpos P ℱ W Ψ (le_refl (0 : ℝ)), ← hIdef] at h
    rw [integral_sub hI2.integrableOn hq.integrableOn] at h
    have h0 : ∀ ω, HRS.qvProcess Ψ 0 ω = 0 := fun ω => by simp [HRS.qvProcess]
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      integral_zero] at h
    linarith
  -- Doob for the martingale `1_A I`
  set ξ : Ω → ℝ := A.indicator fun _ => (1 : ℝ) with hξdef
  have hξm : StronglyMeasurable[ℱ 0] ξ := stronglyMeasurable_const.indicator hA
  have hξb : ∀ ω, ξ ω = 0 ∨ ξ ω = 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [hξdef, h]
  have hMA : Martingale (fun t ω => ξ ω * I t ω) ℱ P := by
    refine HRS.SimpleIntegrand.martingale_mul_left (HRS.martingale_itoIntegral hW hL2) (a := 0)
      (fun s hs => funext fun ω => HRS.itoIntegral_of_nonpos P ℱ W Ψ hs ω) hξm fun s => ?_
    refine ((HRS.memLp_two_itoIntegral hW hL2 s).integrable one_le_two).bdd_mul
      (hξm.mono (ℱ.le 0)).aestronglyMeasurable (c := 1) (Eventually.of_forall fun ω => ?_)
    rcases hξb ω with h | h <;> simp [h]
  have hMAL2 : ∀ t, MemLp (fun ω => ξ ω * I t ω) 2 P := by
    intro t
    refine (HRS.memLp_two_itoIntegral hW hL2 t).of_le
      (((hξm.mono (ℱ.le 0)).aestronglyMeasurable).mul (hIm t).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rcases hξb ω with h | h
    · simp [h]
    · simp only [h, one_mul]; exact le_rfl
  have hdoob := HRS.SimpleIntegrand.doob_L2_continuous hMA (fun ω => continuous_const.mul (hIc ω)) hMAL2 T
  have hsupA : ∀ ω, (⨆ t ∈ Icc (0 : ℝ) T, ‖ξ ω * I t ω‖ₑ) ^ 2 = ENNReal.ofReal (ξ ω * S ω ^ 2) := by
    intro ω
    rcases hξb ω with h | h
    · simp [h]
    · simp only [h, one_mul]
      rw [← ENNReal.ofReal_toReal (iSup_Icc_enorm_ne_top (hIc ω) T), ← ENNReal.ofReal_pow
        ENNReal.toReal_nonneg]
  have hTA : ∀ ω, ‖ξ ω * I T ω‖ₑ ^ 2 = ENNReal.ofReal (ξ ω * I T ω ^ 2) := by
    intro ω
    rcases hξb ω with h | h
    · simp [h]
    · simp only [h, one_mul]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [hsupA, hTA] at hdoob
  have hI2 : Integrable (fun ω => I T ω ^ 2) P := (HRS.memLp_two_itoIntegral hW hL2 T).integrable_sq
  have hξS : Integrable (fun ω => ξ ω * S ω ^ 2) P := by
    have : (fun ω => ξ ω * S ω ^ 2) = A.indicator (fun ω => S ω ^ 2) := by
      funext ω; by_cases h : ω ∈ A <;> simp [hξdef, h]
    rw [this]; exact hS2i.indicator (ℱ.le 0 _ hA)
  have hξI : Integrable (fun ω => ξ ω * I T ω ^ 2) P := by
    have : (fun ω => ξ ω * I T ω ^ 2) = A.indicator (fun ω => I T ω ^ 2) := by
      funext ω; by_cases h : ω ∈ A <;> simp [hξdef, h]
    rw [this]; exact hI2.indicator (ℱ.le 0 _ hA)
  have hnn1 : 0 ≤ᵐ[P] fun ω => ξ ω * S ω ^ 2 :=
    Eventually.of_forall fun ω => by rcases hξb ω with h | h <;> simp [h, sq_nonneg]
  have hnn2 : 0 ≤ᵐ[P] fun ω => ξ ω * I T ω ^ 2 :=
    Eventually.of_forall fun ω => by rcases hξb ω with h | h <;> simp [h, sq_nonneg]
  rw [← ofReal_integral_eq_lintegral_ofReal hξS hnn1, ← ofReal_integral_eq_lintegral_ofReal hξI hnn2,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg_of_ae hnn2))] at hdoob
  have eA1 : ∫ ω, ξ ω * S ω ^ 2 ∂P = ∫ ω in A, S ω ^ 2 ∂P := by
    rw [← integral_indicator (ℱ.le 0 _ hA)]
    congr 1; funext ω; by_cases h : ω ∈ A <;> simp [hξdef, h]
  have eA2 : ∫ ω, ξ ω * I T ω ^ 2 ∂P = ∫ ω in A, I T ω ^ 2 ∂P := by
    rw [← integral_indicator (ℱ.le 0 _ hA)]
    congr 1; funext ω; by_cases h : ω ∈ A <;> simp [hξdef, h]
  rw [eA1, eA2, hiso] at hdoob
  -- `J := ∫_A ⟨I⟩_T ≤ c (h + ∫_A S)`
  set h0 : ℝ := ∫ ω in A, H (Y₀ ω) ∂P with hh0
  set pA : ℝ := P.real A with hpA
  have hJ : ∫ ω in A, HRS.qvProcess Ψ T ω ∂P ≤ c * (h0 + 3 * T * pA + ∫ ω in A, S ω ∂P) := by
    have hq : Integrable (HRS.qvProcess Ψ T) P := HRS.integrable_qvProcess hL2 T
    have hr : IntegrableOn (fun ω => c * (H (Y₀ ω) + 3 * T + S ω)) A P :=
      ((hH0.add ((integrable_const _).integrableOn)).add hSi.integrableOn).const_mul c
    refine (setIntegral_mono_ae hq.integrableOn hr hqvT).trans_eq ?_
    rw [integral_const_mul, integral_add (f := fun ω => H (Y₀ ω) + 3 * T) (g := S)
      (hH0.add ((integrable_const _).integrableOn)) hSi.integrableOn,
      integral_add (f := fun ω => H (Y₀ ω)) (g := fun _ => 3 * T) hH0
      ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
    ring
  -- `∫_A S ≤ 2c P(A) + ∫_A S² / (8c)`
  have hSlin : ∫ ω in A, S ω ∂P ≤ 2 * c * pA + (∫ ω in A, S ω ^ 2 ∂P) / (8 * c) := by
    have hr : IntegrableOn (fun ω => 2 * c + S ω ^ 2 / (8 * c)) A P :=
      ((integrable_const _).integrableOn).add (hS2i.integrableOn.div_const _)
    refine (setIntegral_mono_on hSi.integrableOn hr (ℱ.le 0 _ hA) fun ω _ => ?_).trans_eq ?_
    · have h8 : 0 < 8 * c := by positivity
      rw [show 2 * c + S ω ^ 2 / (8 * c) = (16 * c ^ 2 + S ω ^ 2) / (8 * c) by field_simp; ring,
        le_div_iff₀ h8]
      nlinarith [sq_nonneg (S ω - 4 * c)]
    · rw [integral_add (f := fun _ => 2 * c) (g := fun ω => S ω ^ 2 / (8 * c))
        ((integrable_const _).integrableOn) (hS2i.integrableOn.div_const _),
        setIntegral_const, smul_eq_mul, integral_div]
      ring
  have hJ' : ∫ ω in A, HRS.qvProcess Ψ T ω ∂P ≤ 2 * c * (h0 + 3 * T * pA) + 4 * c ^ 2 * pA := by
    have e1 := hJ
    have e2 := hSlin
    have e3 := hdoob
    set J := ∫ ω in A, HRS.qvProcess Ψ T ω ∂P
    set X := ∫ ω in A, S ω ^ 2 ∂P
    set Y1 := ∫ ω in A, S ω ∂P
    have e4 : c * (X / (8 * c)) = X / 8 := by field_simp
    nlinarith
  refine ⟨S, hSm, hS0, hSi, hS2i, ?_, ?_, hpath⟩
  · have e4 : (∫ ω in A, S ω ^ 2 ∂P) / (8 * c) ≤ (4 * (2 * c * (h0 + 3 * T * pA) + 4 * c ^ 2 * pA)) / (8 * c) :=
      div_le_div_of_nonneg_right (hdoob.trans (by linarith)) (by positivity)
    have e5 : (4 * (2 * c * (h0 + 3 * T * pA) + 4 * c ^ 2 * pA)) / (8 * c) =
        (h0 + 3 * T * pA) + 2 * c * pA := by field_simp; ring
    linarith
  · linarith

omit [IsProbabilityMeasure P] in
/-- The sublevels `{H < n, |x| < n}` exhaust every global collision-free path on `[0,T]`. -/
theorem eventually_le_exitTime {ν : ℝ} {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t ∈ Icc 0 T,
      (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO coulombPotential N n n) 0 ω := by
  filter_upwards [hYU, hτ] with ω hU h2
  have hlt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by rw [h2]; exact WithTop.coe_lt_top _
  have hc : ContinuousOn (fun s => Y s ω) (Icc 0 T) := hY.cont ω T hT (hlt T)
  have hmaps : MapsTo (fun s => Y s ω) (Icc 0 T) (noColl N) := fun s hs => hU s hs.1 (hlt s)
  have hHc : ContinuousOn (fun s => pairEnergy coulombPotential N (Y s ω)) (Icc 0 T) :=
    (continuousOn_pairEnergy isPairPotential_full).comp hc hmaps
  have hXc : ContinuousOn (fun s => ‖(Y s ω).1‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (continuous_fst.comp_continuousOn hc)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddAbove_image hHc
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddAbove_image hXc
  refine ⟨⌈max B₁ B₂⌉₊ + 1, fun n hn t ht => ?_⟩
  have hn' : max B₁ B₂ < n := by
    have := Nat.le_ceil (max B₁ B₂)
    have h' : ((⌈max B₁ B₂⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h'
    linarith
  rw [le_exitTime_iff Y _ ω t]
  intro s hs hst
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht.2⟩
  exact ⟨hmaps hsI, lt_of_le_of_lt (hB₁ ⟨s, hsI, rfl⟩) (lt_of_le_of_lt (le_max_left _ _) hn'),
    lt_of_le_of_lt (hB₂ ⟨s, hsI, rfl⟩) (lt_of_le_of_lt (le_max_right _ _) hn')⟩

omit [IsProbabilityMeasure P] in
/-- Fatou along an eventual pointwise bound. -/
theorem setLIntegral_le_of_eventually {A : Set Ω} {f a : Ω → ℝ≥0∞} {g : ℕ → Ω → ℝ≥0∞}
    (ha : Measurable a) (hg : ∀ n, Measurable (g n))
    (h : ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → f ω ≤ a ω + g n ω) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ ω in A, g n ω ∂P ≤ B) :
    ∫⁻ ω in A, f ω ∂P ≤ ∫⁻ ω in A, a ω ∂P + B := by
  have h1 : ∀ᵐ ω ∂P.restrict A, f ω ≤ liminf (fun n => a ω + g n ω) atTop := by
    filter_upwards [ae_restrict_of_ae h] with ω ⟨n₀, hn₀⟩
    exact le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨n₀, hn₀⟩)
  calc ∫⁻ ω in A, f ω ∂P ≤ ∫⁻ ω in A, liminf (fun n => a ω + g n ω) atTop ∂P := lintegral_mono_ae h1
    _ ≤ liminf (fun n => ∫⁻ ω in A, (a ω + g n ω) ∂P) atTop :=
        lintegral_liminf_le fun n => ha.add (hg n)
    _ ≤ liminf (fun _ : ℕ => ∫⁻ ω in A, a ω ∂P + B) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [lintegral_add_left ha]
        exact add_le_add le_rfl (hB n)
    _ = ∫⁻ ω in A, a ω ∂P + B := liminf_const _

omit [IsProbabilityMeasure P] in
theorem setLIntegral_ofReal_eq_top {A : Set Ω} {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ᵐ ω ∂P.restrict A, 0 ≤ f ω) (h : ¬ IntegrableOn f A P) :
    ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂P = ⊤ := by
  by_contra hne
  exact h ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 (lt_top_iff_ne_top.2 hne)⟩

/-- The constant of `eq:energycond`: `C_T = 3 + 12c + 27T² + 72cT + 48c²`, `c = 4T + 1`. -/
noncomputable def energyCondConst (T : ℝ) : ℝ :=
  3 + 12 * (4 * T + 1) + 27 * T ^ 2 + 72 * (4 * T + 1) * T + 48 * (4 * T + 1) ^ 2

/-- **`eq:energycond`** (the corresponding source passage), at a fixed solution, conditionally on `ℱ₀`. -/
theorem energycond (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, (⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω))) ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal
          (energyCondConst T * (1 + pairEnergy coulombPotential N (Y₀ ω))) ∂P ∧
      ∫⁻ ω in A, (⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy coulombPotential N (Y t ω) ^ 2)) ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal
          (energyCondConst T * (1 + pairEnergy coulombPotential N (Y₀ ω) ^ 2)) ∂P := by
  classical
  set H : PS N → ℝ := pairEnergy coulombPotential N with hHdef
  set C := energyCondConst T with hCdef
  set c : ℝ := 4 * T + 1 with hc
  have hcpos : 0 < c := by positivity
  have hC1 : 3 + 12 * c ≤ C := by
    simp only [hCdef, energyCondConst, ← hc]; nlinarith [sq_nonneg T, sq_nonneg c]
  have hC2 : 27 * T ^ 2 + 12 * c + 72 * c * T + 48 * c ^ 2 ≤ C := by
    simp only [hCdef, energyCondConst, ← hc]; nlinarith
  have hC3 : 2 ≤ C := by nlinarith
  have hC4 : 6 * T + 4 * c ≤ C := by nlinarith
  have hAm : MeasurableSet A := ℱ.le 0 _ hA
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hH0m : Measurable fun ω => H (Y₀ ω) :=
    (measurable_pairEnergy measurable_coulombPotential N).comp hY₀m
  have hH0nn : ∀ᵐ ω ∂P, 0 ≤ H (Y₀ ω) := by
    filter_upwards [hYU, hτ] with ω h1 h2
    have := h1 0 le_rfl (by rw [h2]; exact WithTop.coe_lt_top _)
    rw [hY.init] at this
    exact pairEnergy_nonneg (fun x _ => inv_nonneg.2 (norm_nonneg x)) this
  have hHt : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ H (Y t ω) := by
    filter_upwards [hYU, hτ] with ω h1 h2 t ht
    exact pairEnergy_nonneg (fun x _ => inv_nonneg.2 (norm_nonneg x))
      (h1 t ht.1 (by rw [h2]; exact WithTop.coe_lt_top _))
  have hex := eventually_le_exitTime hT hY hYU hτ
  -- the pathwise bound for all large levels
  have key : ∀ (hint : IntegrableOn (fun ω => H (Y₀ ω)) A P), ∃ S : ℕ → Ω → ℝ,
      (∀ n, Measurable (S n)) ∧ (∀ n ω, 0 ≤ S n ω) ∧ (∀ n, Integrable (S n) P) ∧
      (∀ n, Integrable (fun ω => S n ω ^ 2) P) ∧
      (∀ n, ∫ ω in A, S n ω ∂P ≤ (∫ ω in A, H (Y₀ ω) ∂P) + 3 * T * P.real A + 4 * c * P.real A) ∧
      (∀ n, ∫ ω in A, S n ω ^ 2 ∂P ≤ 8 * c * ((∫ ω in A, H (Y₀ ω) ∂P) + 3 * T * P.real A) +
        16 * c ^ 2 * P.real A) ∧
      ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t ∈ Icc 0 T, H (Y t ω) ≤ H (Y₀ ω) + 3 * T + S n ω := by
    intro hint
    have h := fun n : ℕ => stopped_doob_bound hW hN hν hν1 hT hY₀ hY hYU hτ hA hint n n
    choose S hSm hS0 hSi hS2i hS1 hS2 hSp using h
    refine ⟨S, hSm, hS0, hSi, hS2i, hS1, hS2, ?_⟩
    filter_upwards [ae_all_iff.2 hSp, hex] with ω h1 ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn t ht => h1 n t ht (hn₀ n hn t ht)⟩
  have hint_of : ∀ {f : Ω → ℝ}, Measurable f → (∀ᵐ ω ∂P, 0 ≤ f ω) →
      ¬ IntegrableOn f A P → ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂P = ⊤ := fun hf h0 h =>
    setLIntegral_ofReal_eq_top hf (ae_restrict_of_ae h0) h
  have hlin : ∀ {f : Ω → ℝ}, IntegrableOn f A P → (∀ᵐ ω ∂P, 0 ≤ f ω) →
      ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (∫ ω in A, f ω ∂P) := fun hf h0 =>
    (ofReal_integral_eq_lintegral_ofReal hf (ae_restrict_of_ae h0)).symm
  set pA := P.real A with hpA
  constructor
  · -- first moment
    by_cases hI : IntegrableOn (fun ω => C * (1 + H (Y₀ ω))) A P
    swap
    · have e := hint_of (f := fun ω => C * (1 + H (Y₀ ω)))
        (measurable_const.mul (measurable_const.add hH0m))
        (by filter_upwards [hH0nn] with ω h; exact mul_nonneg (by linarith) (by linarith)) hI
      try simp only at e
      rw [e]
      exact le_top
    have hint : IntegrableOn (fun ω => H (Y₀ ω)) A P := by
      have := (hI.div_const C).sub ((integrable_const (1 : ℝ)).integrableOn)
      refine IntegrableOn.congr_fun this (fun ω _ => ?_) hAm
      simp only [Pi.sub_apply]
      rw [mul_div_cancel_left₀ _ (by linarith : C ≠ 0)]
      ring
    obtain ⟨S, hSm, hS0, hSi, -, hS1, -, hSp⟩ := key hint
    have hbd := setLIntegral_le_of_eventually (P := P) (A := A)
      (f := fun ω => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (H (Y t ω)))
      (a := fun ω => ENNReal.ofReal (H (Y₀ ω) + 3 * T)) (g := fun n ω => ENNReal.ofReal (S n ω))
      (hH0m.add measurable_const).ennreal_ofReal (fun n => (hSm n).ennreal_ofReal)
      (by
        filter_upwards [hSp] with ω ⟨n₀, hn₀⟩
        exact ⟨n₀, fun n hn => iSup₂_le fun t ht =>
          (ENNReal.ofReal_le_ofReal (hn₀ n hn t ht)).trans ENNReal.ofReal_add_le⟩)
      (B := ENNReal.ofReal ((∫ ω in A, H (Y₀ ω) ∂P) + 3 * T * pA + 4 * c * pA))
      (fun n => by
        rw [hlin (hSi n).integrableOn (Eventually.of_forall (hS0 n))]
        exact ENNReal.ofReal_le_ofReal (hS1 n))
    refine hbd.trans ?_
    have hnn : ∀ᵐ ω ∂P, 0 ≤ H (Y₀ ω) + 3 * T := by
      filter_upwards [hH0nn] with ω h; positivity
    have hnn' : ∀ᵐ ω ∂P, 0 ≤ C * (1 + H (Y₀ ω)) := by
      filter_upwards [hH0nn] with ω h; exact mul_nonneg (by linarith) (by linarith)
    have e1 := hlin (f := fun ω => H (Y₀ ω) + 3 * T) (hint.add ((integrable_const _).integrableOn)) hnn
    have e2 := hlin (f := fun ω => C * (1 + H (Y₀ ω))) hI hnn'
    try simp only at e1 e2
    rw [e1, e2,
      ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae hnn))
        (by have := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hH0nn) (s := A); positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have i1 : ∫ ω in A, (H (Y₀ ω) + 3 * T) ∂P = (∫ ω in A, H (Y₀ ω) ∂P) + 3 * T * pA := by
      rw [integral_add (f := fun ω => H (Y₀ ω)) (g := fun _ => 3 * T) hint
        ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
      ring
    have i2 : ∫ ω in A, C * (1 + H (Y₀ ω)) ∂P = C * (pA + ∫ ω in A, H (Y₀ ω) ∂P) := by
      rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => H (Y₀ ω))
        ((integrable_const _).integrableOn) hint, setIntegral_const, smul_eq_mul, mul_one]
    rw [i1, i2]
    have hh0 : 0 ≤ ∫ ω in A, H (Y₀ ω) ∂P := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hH0nn)
    have hpA0 : 0 ≤ pA := measureReal_nonneg
    nlinarith
  · -- second moment
    by_cases hI : IntegrableOn (fun ω => C * (1 + H (Y₀ ω) ^ 2)) A P
    swap
    · have e := hint_of (f := fun ω => C * (1 + H (Y₀ ω) ^ 2))
        (measurable_const.mul (measurable_const.add (hH0m.pow_const 2)))
        (Eventually.of_forall fun ω => mul_nonneg (by linarith) (by positivity)) hI
      try simp only at e
      rw [e]
      exact le_top
    have hint2 : IntegrableOn (fun ω => H (Y₀ ω) ^ 2) A P := by
      have := (hI.div_const C).sub ((integrable_const (1 : ℝ)).integrableOn)
      refine IntegrableOn.congr_fun this (fun ω _ => ?_) hAm
      simp only [Pi.sub_apply]
      rw [mul_div_cancel_left₀ _ (by linarith : C ≠ 0)]
      ring
    have hint : IntegrableOn (fun ω => H (Y₀ ω)) A P := by
      refine Integrable.mono' ((hint2.add ((integrable_const (1 : ℝ)).integrableOn)).div_const 2)
        hH0m.aestronglyMeasurable (ae_restrict_of_ae ?_)
      filter_upwards [hH0nn] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (H (Y₀ ω) - 1)]
    obtain ⟨S, hSm, hS0, -, hS2i, -, hS2, hSp⟩ := key hint
    have hbd := setLIntegral_le_of_eventually (P := P) (A := A)
      (f := fun ω => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (H (Y t ω) ^ 2))
      (a := fun ω => ENNReal.ofReal (3 * (H (Y₀ ω) ^ 2 + 9 * T ^ 2)))
      (g := fun n ω => ENNReal.ofReal (3 * S n ω ^ 2))
      ((measurable_const.mul ((hH0m.pow_const 2).add measurable_const))).ennreal_ofReal
      (fun n => (measurable_const.mul ((hSm n).pow_const 2)).ennreal_ofReal)
      (by
        filter_upwards [hSp, hHt] with ω ⟨n₀, hn₀⟩ hpos
        refine ⟨n₀, fun n hn => iSup₂_le fun t ht => ?_⟩
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have h1 := hn₀ n hn t ht
        have h2 := hpos t ht
        have h3 : H (Y t ω) ^ 2 ≤ (H (Y₀ ω) + 3 * T + S n ω) ^ 2 := pow_le_pow_left₀ h2 h1 2
        nlinarith [sq_nonneg (H (Y₀ ω) - 3 * T), sq_nonneg (H (Y₀ ω) - S n ω),
          sq_nonneg (3 * T - S n ω)])
      (B := ENNReal.ofReal (3 * (8 * c * ((∫ ω in A, H (Y₀ ω) ∂P) + 3 * T * pA) +
        16 * c ^ 2 * pA)))
      (fun n => by
        rw [hlin ((hS2i n).integrableOn.const_mul 3)
          (Eventually.of_forall fun ω => by positivity), integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (by linarith [hS2 n]))
    refine hbd.trans ?_
    have hnn : ∀ᵐ ω ∂P, 0 ≤ 3 * (H (Y₀ ω) ^ 2 + 9 * T ^ 2) :=
      Eventually.of_forall fun ω => by positivity
    have hnn' : ∀ᵐ ω ∂P, 0 ≤ C * (1 + H (Y₀ ω) ^ 2) :=
      Eventually.of_forall fun ω => mul_nonneg (by linarith) (by positivity)
    have hh0 : 0 ≤ ∫ ω in A, H (Y₀ ω) ∂P := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hH0nn)
    have hpA0 : 0 ≤ pA := measureReal_nonneg
    have e1 := hlin (f := fun ω => 3 * (H (Y₀ ω) ^ 2 + 9 * T ^ 2))
      (Integrable.const_mul (f := fun ω => H (Y₀ ω) ^ 2 + 9 * T ^ 2)
        (Integrable.add (f := fun ω => H (Y₀ ω) ^ 2) (g := fun _ => 9 * T ^ 2) hint2
          ((integrable_const (9 * T ^ 2)).integrableOn)) 3) hnn
    have e2 := hlin (f := fun ω => C * (1 + H (Y₀ ω) ^ 2)) hI hnn'
    try simp only at e1 e2
    rw [e1, e2,
      ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae hnn)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have i1 : ∫ ω in A, 3 * (H (Y₀ ω) ^ 2 + 9 * T ^ 2) ∂P =
        3 * ((∫ ω in A, H (Y₀ ω) ^ 2 ∂P) + 9 * T ^ 2 * pA) := by
      rw [integral_const_mul, integral_add (f := fun ω => H (Y₀ ω) ^ 2) (g := fun _ => 9 * T ^ 2)
        hint2 ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
      ring
    have i2 : ∫ ω in A, C * (1 + H (Y₀ ω) ^ 2) ∂P = C * (pA + ∫ ω in A, H (Y₀ ω) ^ 2 ∂P) := by
      rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => H (Y₀ ω) ^ 2)
        ((integrable_const _).integrableOn) hint2, setIntegral_const, smul_eq_mul, mul_one]
    rw [i1, i2]
    -- `∫_A H(0) ≤ (P(A) + ∫_A H(0)²)/2`
    have hlin1 : ∫ ω in A, H (Y₀ ω) ∂P ≤ (pA + ∫ ω in A, H (Y₀ ω) ^ 2 ∂P) / 2 := by
      have hg : IntegrableOn (fun ω => (1 + H (Y₀ ω) ^ 2) / 2) A P :=
        Integrable.div_const (f := fun ω => 1 + H (Y₀ ω) ^ 2)
          (Integrable.add (f := fun _ => (1 : ℝ)) (g := fun ω => H (Y₀ ω) ^ 2)
            ((integrable_const _).integrableOn) hint2) 2
      have := setIntegral_mono_on (f := fun ω => H (Y₀ ω)) hint hg
        hAm (fun ω _ => by nlinarith [sq_nonneg (H (Y₀ ω) - 1)])
      rw [integral_div, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => H (Y₀ ω) ^ 2)
        ((integrable_const _).integrableOn) hint2, setIntegral_const, smul_eq_mul, mul_one] at this
      exact this
    have hk : 0 ≤ ∫ ω in A, H (Y₀ ω) ^ 2 ∂P :=
      setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun ω => sq_nonneg _)
    nlinarith

end TerminalFieldCoulomb.Hierarchy
