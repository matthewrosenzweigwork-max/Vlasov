import Mathlib
import TerminalFieldCoulomb.Hierarchy.EnergyTail
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTailUniform

/-!
# The energy tail bound with bounded forcing (manuscript the corresponding source passage, `eq:aux` case)

Source (the corresponding source passage). "Uniform boundedness of `Fᵢ`, optional stopping, and Gronwall give
`P(sup_{s≤T} H > U) ≤ C_T (1 + E H(0))/U`", with `Fᵢ = E(s,Xᵢ) + cᵢ` in `eq:aux`
(`|Fᵢ| ≤ sup|E| + 2 sup b`, the corresponding source passage).

Formal content. For a pair potential `G ≥ 0` diverging at the origin and a locally Lipschitz force
drift `dX = V ds, dV = (N⁻¹ ∑ K_G + F) ds + √(2ν) dW` with `|Fᵢ(s, y)| ≤ C_F` on `[0, T]`
(`0 ≤ ν ≤ 1`, `N ≥ 1`), for every global collision-free strong solution:
* `stopped_bound_forced`: at one sublevel `{H < M, |x| < R}`, with `S = sup_{[0,T]} |M_t|`,
  `K = 3T + C_F² T²`, `c = 8T + 1`, `h = ∫_A H(0) + K P(A)` (`A ∈ ℱ₀`):
  `∫_A S ≤ h + 4c P(A)` and, up to the exit, `H(Y_t) ≤ 2(H(0) + K + S)`. The pathwise bound
  replaces the source's Gronwall step by a maximum argument: at a maximiser `s*` of `H` on
  `[0, t]`, `N⁻¹ ∑ ⟪Vᵢ, Fᵢ⟫ ≤ C_F √(2H) ≤ C_F √(2H(s*))`, so
  `H(s*) ≤ H(0) + 3T + C_F T √(2 H(s*)) + S`, whence `H(s*) ≤ 2(H(0) + K + S)`.
* `energy_moment_forced`: `∫_A sup_{[0,T]} H ≤ ∫_A C (1 + H(0))` with the explicit
  `C = tailForcedConst T C_F = 4 + 4(3T + C_F² T²) + 8(8T + 1)` (Fatou over the sublevels).
* `energy_tail_forced`: `P(U ≤ sup_{[0,T]} H) ≤ (∫ C (1 + H(0)) dP)/U`.
* `energy_tail_aux` (the corresponding source passage for `eq:aux`, `G = g_L`): for a prescribed Lipschitz space field `E`
  bounded on `[0,T]` there is `C_E ≥ 0` (depending only on `sup_{[0,T]} |E|`) such that for every
  `B̄ ≥ 0`, with `C_T = tailForcedConst T (C_E + 2B̄)`, for all `ψ, ξ, a, b` with `b ≤ B̄` on
  `[0,T]`, every probability space, Brownian filtration, `N ≥ 1`, `0 ≤ ν ≤ 1` and every global
  collision-free solution of `eq:aux`: `P(U ≤ sup_{[0,T]} H^a) ≤ C_T (1 + E H^a(0))/U`. The
  constant is chosen before `ψ, ξ, a, b, N, ν` and `(Ω, P, W)`; the consumer takes `B̄ = 1`
  (`eventually_bParam_le_one`). `energy_tail_aux_vpField`: the instance `E = clampField 1 f T₀`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {G : Space → ℝ} {KG : Space → Space} {N : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- Absorption: `x ≤ α + β √(2x)`, `x ≥ 0`, `β ≥ 0` gives `x ≤ 2α + 2β²`. -/
theorem le_of_le_add_mul_sqrt {x α β : ℝ} (hx : 0 ≤ x)
    (h : x ≤ α + β * Real.sqrt (2 * x)) : x ≤ 2 * α + 2 * β ^ 2 := by
  have hq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * x)
  have hq0 := Real.sqrt_nonneg (2 * x)
  nlinarith [sq_nonneg (Real.sqrt (2 * x) - 2 * β)]

/-- **Stopped bound with bounded forcing** at one sublevel `{H < M, |x| < R}`. -/
theorem stopped_bound_forced (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hG : IsPairPotential G KG)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T : ℝ} (hT : 0 ≤ T) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N), ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hH0 : IntegrableOn (fun ω => pairEnergy G N (Y₀ ω)) A P) (M R : ℝ) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧ Integrable S P ∧
      ∫ ω in A, S ω ∂P ≤ (∫ ω in A, pairEnergy G N (Y₀ ω) ∂P) + (3 * T + CF ^ 2 * T ^ 2) *
        P.real A + 4 * (8 * T + 1) * P.real A ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
        (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N M R) 0 ω →
        pairEnergy G N (Y t ω) ≤ 2 * (pairEnergy G N (Y₀ ω) + (3 * T + CF ^ 2 * T ^ 2) + S ω) := by
  classical
  obtain ⟨Ψ, σ, hL2, -, hρY, hid, hvan, -, hqv⟩ :=
    energy_identity_wired hW hN hν hG hG0 hGinf hbL hT hY₀ hY hYU M R
  set H : PS N → ℝ := pairEnergy G N with hHdef
  set K : ℝ := 3 * T + CF ^ 2 * T ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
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
  have hH0nn : ∀ᵐ ω ∂P, 0 ≤ H (Y₀ ω) := by
    filter_upwards [hYU, hτ] with ω h1 h2
    have := h1 0 le_rfl (by rw [h2]; exact WithTop.coe_lt_top _)
    rw [hY.init] at this
    exact pairEnergy_nonneg hG0 this
  -- the pathwise bound up to the exit (maximum argument in place of Gronwall)
  have hpath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N M R) 0 ω →
      H (Y t ω) ≤ 2 * (H (Y₀ ω) + K + S ω) := by
    filter_upwards [hid, hτ, hYU] with ω h1 h2 hU t ht hte
    have hlt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by rw [h2]; exact WithTop.coe_lt_top _
    have hc : ContinuousOn (fun s => H (Y s ω)) (Icc 0 t) :=
      (continuousOn_pairEnergy hG).comp (hY.cont ω t ht.1 (hlt t)) fun s hs => hU s hs.1 (hlt s)
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1) hc
    have hmT : m ∈ Icc 0 T := ⟨hm.1, hm.2.trans ht.2⟩
    have hme : (m : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N M R) 0 ω :=
      (WithTop.coe_le_coe.2 hm.2).trans hte
    obtain ⟨hint, he⟩ := h1 m hmT (hlt m) hme
    set x := H (Y m ω)
    have hx0 : 0 ≤ x := pairEnergy_nonneg hG0 (hU m hm.1 (hlt m))
    have hbd : ∀ u ∈ Icc 0 m, 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(Y u ω).2 i, F u (Y u ω) i⟫ ≤
        3 + CF * Real.sqrt (2 * x) := by
      intro u hu
      have huU := hU u hu.1 (hlt u)
      have h3 := inner_sum_le_sqrt hG0 huU hCF (Fv := F u (Y u ω))
        (hFb u ⟨hu.1, hu.2.trans hmT.2⟩ (Y u ω))
      have h4 : H (Y u ω) ≤ x := hmax ⟨hu.1, hu.2.trans hm.2⟩
      have h5 : CF * Real.sqrt (2 * H (Y u ω)) ≤ CF * Real.sqrt (2 * x) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCF
      have h6 : 3 * ν ≤ 3 := by linarith
      exact (add_le_add h6 (h3.trans h5))
    have hint2 := setIntegral_mono_on hint (integrableOn_const (C := 3 + CF * Real.sqrt (2 * x))
      (by simp)) measurableSet_Icc hbd
    rw [setIntegral_const, Real.volume_real_Icc_of_le hm.1, smul_eq_mul, sub_zero] at hint2
    have hI : I m ω ≤ S ω := (le_abs_self _).trans (abs_le_iSup_Icc_toReal (hIc ω) hmT)
    have hq0 : 0 ≤ 3 + CF * Real.sqrt (2 * x) := by positivity
    have hmul : m * (3 + CF * Real.sqrt (2 * x)) ≤ T * (3 + CF * Real.sqrt (2 * x)) :=
      mul_le_mul_of_nonneg_right hmT.2 hq0
    have hx : x ≤ (H (Y₀ ω) + 3 * T + S ω) + (CF * T) * Real.sqrt (2 * x) := by
      have : x = H (Y₀ ω) + (∫ s in Icc 0 m, (3 * ν + (N : ℝ)⁻¹ *
          ∑ i, ⟪(Y s ω).2 i, F s (Y s ω) i⟫)) + I m ω := he
      nlinarith
    have hfin := le_of_le_add_mul_sqrt hx0 hx
    have : H (Y t ω) ≤ x := hmax ⟨ht.1, le_rfl⟩
    rw [hKdef]
    nlinarith
  -- the quadratic variation at `T`, pointwise
  set c : ℝ := 8 * T + 1 with hc
  have hcpos : 0 < c := by positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hqvT : ∀ᵐ ω ∂P, HRS.qvProcess Ψ T ω ≤ c * (H (Y₀ ω) + K + S ω) := by
    filter_upwards [hqv, hpath, hρY, hτ, hYU, (HRS.integrable_sq_of_isProgressiveL2 hL2 T).1,
      hH0nn] with ω hq hp hr h2 hU hint hH0
    have hB : ∀ s ∈ Icc 0 T, ∑ k, Ψ s ω k ^ 2 ≤ 8 * (H (Y₀ ω) + K + S ω) := by
      intro s hs
      have hsτ : (s : WithTop ℝ) < τ ω := by rw [h2]; exact WithTop.coe_lt_top _
      by_cases hsσ : (s : WithTop ℝ) ≤ σ ω
      · have hsU := hU s hs.1 hsτ
        have h1 := (hq s hs hsτ hsσ).1
        rw [← sum_sq_fderiv_pairEnergy_noise hG hν hsU] at h1
        have h2' := qv_le hG hG0 hN hν hsU
        have hHs := hp s hs ((hr s hs.1 hsτ).1 hsσ)
        have hHn : 0 ≤ H (Y s ω) := pairEnergy_nonneg hG0 hsU
        have h5 : 4 * ν * H (Y s ω) / N ≤ 4 * H (Y s ω) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      · have hz := hvan s ω (Or.inr (not_le.1 hsσ))
        simp only [hz, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        have := hS0 ω
        linarith
    have hmono := setIntegral_mono_on hint (integrableOn_const (C := 8 * (H (Y₀ ω) + K + S ω))
      (by simp)) measurableSet_Icc hB
    rw [setIntegral_const, Real.volume_real_Icc_of_le hT, smul_eq_mul, sub_zero] at hmono
    show (∫ s in Icc 0 T, ∑ k, Ψ s ω k ^ 2) ≤ _
    have hpos : 0 ≤ H (Y₀ ω) + K + S ω := by have := hS0 ω; linarith
    nlinarith
  -- Itô isometry on `A`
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
  set h0 : ℝ := ∫ ω in A, H (Y₀ ω) ∂P with hh0
  set pA : ℝ := P.real A with hpA
  have hJ : ∫ ω in A, HRS.qvProcess Ψ T ω ∂P ≤ c * (h0 + K * pA + ∫ ω in A, S ω ∂P) := by
    have hq : Integrable (HRS.qvProcess Ψ T) P := HRS.integrable_qvProcess hL2 T
    have hr : IntegrableOn (fun ω => c * (H (Y₀ ω) + K + S ω)) A P :=
      ((hH0.add ((integrable_const _).integrableOn)).add hSi.integrableOn).const_mul c
    refine (setIntegral_mono_ae hq.integrableOn hr hqvT).trans_eq ?_
    rw [integral_const_mul, integral_add (f := fun ω => H (Y₀ ω) + K) (g := S)
      (hH0.add ((integrable_const _).integrableOn)) hSi.integrableOn,
      integral_add (f := fun ω => H (Y₀ ω)) (g := fun _ => K) hH0
      ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
    ring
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
  have hJ' : ∫ ω in A, HRS.qvProcess Ψ T ω ∂P ≤ 2 * c * (h0 + K * pA) + 4 * c ^ 2 * pA := by
    have e1 := hJ
    have e2 := hSlin
    have e3 := hdoob
    set J := ∫ ω in A, HRS.qvProcess Ψ T ω ∂P
    set X := ∫ ω in A, S ω ^ 2 ∂P
    set Y1 := ∫ ω in A, S ω ∂P
    have e4 : c * (X / (8 * c)) = X / 8 := by field_simp
    nlinarith
  refine ⟨S, hSm, hS0, hSi, ?_, hpath⟩
  have e4 : (∫ ω in A, S ω ^ 2 ∂P) / (8 * c) ≤ (4 * (2 * c * (h0 + K * pA) + 4 * c ^ 2 * pA)) / (8 * c) :=
    div_le_div_of_nonneg_right (hdoob.trans (by linarith)) (by positivity)
  have e5 : (4 * (2 * c * (h0 + K * pA) + 4 * c ^ 2 * pA)) / (8 * c) =
      (h0 + K * pA) + 2 * c * pA := by field_simp; ring
  linarith

omit [IsProbabilityMeasure P] in
/-- The sublevels `{H < n, |x| < n}` exhaust every global collision-free path on `[0,T]`. -/
theorem eventually_le_exitTime_of {b : ℝ → PS N → PS N} {σv : Fin N × Fin 3 → PS N}
    (hG : IsPairPotential G KG) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σv Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t ∈ Icc 0 T,
      (t : WithTop ℝ) ≤ HRS.exitTime Y (energySublevelO G N n n) 0 ω := by
  filter_upwards [hYU, hτ] with ω hU h2
  have hlt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by rw [h2]; exact WithTop.coe_lt_top _
  have hc : ContinuousOn (fun s => Y s ω) (Icc 0 T) := hY.cont ω T hT (hlt T)
  have hmaps : MapsTo (fun s => Y s ω) (Icc 0 T) (noColl N) := fun s hs => hU s hs.1 (hlt s)
  have hHc : ContinuousOn (fun s => pairEnergy G N (Y s ω)) (Icc 0 T) :=
    (continuousOn_pairEnergy hG).comp hc hmaps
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
/-- `ω ↦ sup_{[0,T]} H(Y_t)` is a.e. measurable. -/
theorem aemeasurable_iSup_pairEnergy_of {b : ℝ → PS N → PS N} {σv : Fin N × Fin 3 → PS N}
    (hG : IsPairPotential G KG) (hGm : Measurable G) {T : ℝ} (hT : 0 ≤ T) {Y₀ : Ω → PS N}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σv Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy G N (Y t ω))) P := by
  obtain ⟨D, hDc, hDs, hDd⟩ := TopologicalSpace.exists_countable_dense_subset (Icc (0 : ℝ) T)
  have hHm := measurable_pairEnergy hGm N
  refine ⟨fun ω => ⨆ d ∈ D, ENNReal.ofReal (pairEnergy G N (Y d ω)),
    Measurable.biSup D hDc fun d _ =>
      (hHm.comp ((hY.adapted d).mono (ℱ.le d) le_rfl)).ennreal_ofReal, ?_⟩
  filter_upwards [hYU, hτ] with ω hU h2
  have hlt : ∀ s : ℝ, (s : WithTop ℝ) < τ ω := fun s => by rw [h2]; exact WithTop.coe_lt_top _
  have hc : ContinuousOn (fun s => Y s ω) (Icc 0 T) := hY.cont ω T hT (hlt T)
  have hφ : ContinuousOn (fun s => ENNReal.ofReal (pairEnergy G N (Y s ω))) (Icc 0 T) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_pairEnergy hG).comp hc fun s hs => hU s hs.1 (hlt s))
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun d hd =>
    le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) =>
      ENNReal.ofReal (pairEnergy G N (Y t ω))) d (hDs hd))
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (hDd ht)
  have h1 : Tendsto (fun n => ENNReal.ofReal (pairEnergy G N (Y (u n) ω))) atTop
      (𝓝 (ENNReal.ofReal (pairEnergy G N (Y t ω)))) :=
    (hφ t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => hDs (hu n)⟩)
  exact le_of_tendsto' h1 fun n => le_iSup₂ (f := fun d (_ : d ∈ D) =>
    ENNReal.ofReal (pairEnergy G N (Y d ω))) (u n) (hu n)

/-- The constant of the corresponding source passage with forcing bound `C_F`:
`C = 4 + 4(3T + C_F² T²) + 8(8T + 1)` (a closed formula in `T` and `C_F`). -/
noncomputable def tailForcedConst (T CF : ℝ) : ℝ :=
  4 + 4 * (3 * T + CF ^ 2 * T ^ 2) + 8 * (8 * T + 1)

/-- **First energy moment with bounded forcing**, conditionally on `ℱ₀`:
`∫_A sup_{[0,T]} H ≤ ∫_A C (1 + H(0))`, `C = tailForcedConst T C_F`. -/
theorem energy_moment_forced (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T : ℝ} (hT : 0 ≤ T) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N), ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, (⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy G N (Y t ω))) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (tailForcedConst T CF * (1 + pairEnergy G N (Y₀ ω))) ∂P := by
  classical
  set H : PS N → ℝ := pairEnergy G N with hHdef
  set C := tailForcedConst T CF with hCdef
  set K : ℝ := 3 * T + CF ^ 2 * T ^ 2 with hKdef
  set c : ℝ := 8 * T + 1 with hc
  have hK0 : 0 ≤ K := by positivity
  have hC4 : 4 ≤ C := by simp only [hCdef, tailForcedConst]; nlinarith
  have hCK : 4 * K + 8 * c ≤ C := by simp only [hCdef, tailForcedConst, ← hKdef, ← hc]; linarith
  have hAm : MeasurableSet A := ℱ.le 0 _ hA
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hH0m : Measurable fun ω => H (Y₀ ω) := (measurable_pairEnergy hGm N).comp hY₀m
  have hH0nn : ∀ᵐ ω ∂P, 0 ≤ H (Y₀ ω) := by
    filter_upwards [hYU, hτ] with ω h1 h2
    have := h1 0 le_rfl (by rw [h2]; exact WithTop.coe_lt_top _)
    rw [hY.init] at this
    exact pairEnergy_nonneg hG0 this
  have hex := eventually_le_exitTime_of hG hT hY hYU hτ
  have hlin : ∀ {f : Ω → ℝ}, IntegrableOn f A P → (∀ᵐ ω ∂P, 0 ≤ f ω) →
      ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (∫ ω in A, f ω ∂P) := fun hf h0 =>
    (ofReal_integral_eq_lintegral_ofReal hf (ae_restrict_of_ae h0)).symm
  set pA := P.real A with hpA
  by_cases hI : IntegrableOn (fun ω => C * (1 + H (Y₀ ω))) A P
  swap
  · have e := setLIntegral_ofReal_eq_top (f := fun ω => C * (1 + H (Y₀ ω)))
      (measurable_const.mul (measurable_const.add hH0m))
      (ae_restrict_of_ae (by filter_upwards [hH0nn] with ω h; exact mul_nonneg (by linarith) (by linarith))) hI
    try simp only at e
    rw [e]
    exact le_top
  have hint : IntegrableOn (fun ω => H (Y₀ ω)) A P := by
    have := (hI.div_const C).sub ((integrable_const (1 : ℝ)).integrableOn)
    refine IntegrableOn.congr_fun this (fun ω _ => ?_) hAm
    simp only [Pi.sub_apply]
    rw [mul_div_cancel_left₀ _ (by linarith : C ≠ 0)]
    ring
  have h := fun n : ℕ => stopped_bound_forced hW hN hν hν1 hG hG0 hGinf hbL hT hCF hFb hY₀ hY hYU
    hτ hA hint n n
  choose S hSm hS0 hSi hS1 hSp using h
  have hbd := setLIntegral_le_of_eventually (P := P) (A := A)
    (f := fun ω => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (H (Y t ω)))
    (a := fun ω => ENNReal.ofReal (2 * (H (Y₀ ω) + K))) (g := fun n ω => ENNReal.ofReal (2 * S n ω))
    (measurable_const.mul (hH0m.add measurable_const)).ennreal_ofReal
    (fun n => (measurable_const.mul (hSm n)).ennreal_ofReal)
    (by
      filter_upwards [ae_all_iff.2 hSp, hex] with ω h1 ⟨n₀, hn₀⟩
      refine ⟨n₀, fun n hn => iSup₂_le fun t ht => ?_⟩
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have := h1 n t ht (hn₀ n hn t ht)
      linarith)
    (B := ENNReal.ofReal (2 * ((∫ ω in A, H (Y₀ ω) ∂P) + K * pA + 4 * c * pA)))
    (fun n => by
      rw [hlin ((hSi n).integrableOn.const_mul 2) (Eventually.of_forall fun ω => by
        have := hS0 n ω; positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (by linarith [hS1 n]))
  refine hbd.trans ?_
  have hnn : ∀ᵐ ω ∂P, 0 ≤ 2 * (H (Y₀ ω) + K) := by
    filter_upwards [hH0nn] with ω h; positivity
  have hnn' : ∀ᵐ ω ∂P, 0 ≤ C * (1 + H (Y₀ ω)) := by
    filter_upwards [hH0nn] with ω h; exact mul_nonneg (by linarith) (by linarith)
  have hh0 : 0 ≤ ∫ ω in A, H (Y₀ ω) ∂P := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hH0nn)
  have hpA0 : 0 ≤ pA := measureReal_nonneg
  have e1 := hlin (f := fun ω => 2 * (H (Y₀ ω) + K))
    ((hint.add ((integrable_const K).integrableOn)).const_mul 2) hnn
  have e2 := hlin (f := fun ω => C * (1 + H (Y₀ ω))) hI hnn'
  try simp only at e1 e2
  rw [e1, e2, ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae hnn)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : ∫ ω in A, 2 * (H (Y₀ ω) + K) ∂P = 2 * ((∫ ω in A, H (Y₀ ω) ∂P) + K * pA) := by
    rw [integral_const_mul, integral_add (f := fun ω => H (Y₀ ω)) (g := fun _ => K) hint
      ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
    ring
  have i2 : ∫ ω in A, C * (1 + H (Y₀ ω)) ∂P = C * (pA + ∫ ω in A, H (Y₀ ω) ∂P) := by
    rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => H (Y₀ ω))
      ((integrable_const _).integrableOn) hint, setIntegral_const, smul_eq_mul, mul_one]
  rw [i1, i2]
  nlinarith

/-- **the corresponding source passage with bounded forcing**: `P(U ≤ sup_{[0,T]} H) ≤ (∫ C (1 + H(0)) dP)/U`. -/
theorem energy_tail_forced (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T : ℝ} (hT : 0 ≤ T) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N), ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) {U : ℝ} (hU : 0 < U) :
    P {ω | ENNReal.ofReal U ≤ ⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy G N (Y t ω))} ≤
      (∫⁻ ω, ENNReal.ofReal (tailForcedConst T CF * (1 + pairEnergy G N (Y₀ ω))) ∂P) /
        ENNReal.ofReal U := by
  refine (meas_ge_le_lintegral_div (aemeasurable_iSup_pairEnergy_of hG hGm hT hY hYU hτ)
    (ENNReal.ofReal_pos.2 hU).ne' ENNReal.ofReal_ne_top).trans ?_
  have h := energy_moment_forced hW hN hν hν1 hG hGm hG0 hGinf hbL hT hCF hFb hY₀ hY hYU hτ
    (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  exact ENNReal.div_le_div_right h _

universe u

/-- **the corresponding source passage for `eq:aux`** (`G = g_L`, `Fᵢ = E(s,Xᵢ) + cᵢ`, `|Fᵢ| ≤ sup|E| + 2 sup b`), with the
constant chosen before `ψ, ξ, a, b, N, ν` and the probability space. -/
theorem energy_tail_aux {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {T : ℝ} (hT : 0 ≤ T)
    (hEb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ Bbar : ℝ, 0 ≤ Bbar →
      ∀ (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ), IsRadialMollifier ψ →
      IsClipProfile ξ → 0 < a → Continuous b → (∀ s, 0 < b s) → (∀ s ∈ Icc 0 T, b s ≤ Bbar) →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ᵐ ω ∂P, τ ω = ⊤) → ∀ U : ℝ, 0 < U →
      P {ω | ENNReal.ofReal U ≤
          ⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy (potentialLocal ψ a) N (Y t ω))} ≤
        (∫⁻ ω, ENNReal.ofReal (tailForcedConst T (CE + 2 * Bbar) *
          (1 + pairEnergy (potentialLocal ψ a) N (Y₀ ω))) ∂P) / ENNReal.ofReal U := by
  obtain ⟨C, hC⟩ := hEb
  refine ⟨max C 0, le_max_right _ _, fun Bbar hBbar ψ ξ a b hψ hξ ha hb hbpos hbB Ω mΩ P _
    ℱ N W hW hN ν hν hν1 Y₀ hY₀ τ Y hsol hYU hτ U hU => ?_⟩
  have hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N),
      ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖ ≤ max C 0 + 2 * Bbar := by
    intro s hs y i
    have h1 := hC s hs (y.1 i)
    have h2 := norm_clipTerm_le (ψ := ψ) hξ (hbpos s) E a N y.1 i
    have h3 : b s ≤ Bbar := hbB s hs
    calc ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖
        ≤ ‖E s (y.1 i)‖ + ‖clipTerm ψ ξ a b E N s y.1 i‖ := norm_add_le _ _
      _ ≤ max C 0 + 2 * Bbar := by linarith [le_max_left C 0]
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hsol
  exact energy_tail_forced hW hN hν hν1 (isPairPotential_local hψ ha)
    (measurable_potentialLocal hψ ha) (fun x hx => hψ.potentialLocal_nonneg ha hx)
    (hψ.tendsto_potentialLocal_atTop ha) hL hT (by positivity) hFb hY₀ hsol hYU hτ hU

/-- **Instance: the prescribed VP field** `E = clampField 1 f T₀` (advisory A4). -/
theorem energy_tail_aux_vpField {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {f₀ : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ Bbar : ℝ, 0 ≤ Bbar →
      ∀ (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ), IsRadialMollifier ψ →
      IsClipProfile ξ → 0 < a → Continuous b → (∀ s, 0 < b s) → (∀ s ∈ Icc 0 T, b s ≤ Bbar) →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T₀) N) (noiseVec N ν)
        Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ᵐ ω ∂P, τ ω = ⊤) → ∀ U : ℝ, 0 < U →
      P {ω | ENNReal.ofReal U ≤
          ⨆ t ∈ Icc 0 T, ENNReal.ofReal (pairEnergy (potentialLocal ψ a) N (Y t ω))} ≤
        (∫⁻ ω, ENNReal.ofReal (tailForcedConst T (CE + 2 * Bbar) *
          (1 + pairEnergy (potentialLocal ψ a) N (Y₀ ω))) ∂P) / ENNReal.ofReal U := by
  obtain ⟨DE, hDE, -, ⟨M, -, hM⟩, -⟩ := Prescribed.vpField_isC1SpaceField hT₀ hf hfs
  exact energy_tail_aux.{u} hDE.toIsLipSpaceField hT ⟨M, fun s _ x => hM s x⟩

end TerminalFieldCoulomb.Hierarchy
