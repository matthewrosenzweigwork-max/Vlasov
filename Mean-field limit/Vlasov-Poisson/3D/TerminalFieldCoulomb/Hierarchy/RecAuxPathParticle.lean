import Mathlib
import TerminalFieldCoulomb.Hierarchy.RecAuxPathRef

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

/-!
# One-particle trajectory comparison for `eq:aux` (`rec_aux_path`, the corresponding source passage)

Source (the corresponding source passage): with `D_i = |X_i − X_i^0|² + |V_i − V_i^0|²` and
`B_i = N⁻¹ ∑_{j≠i} K_L(X_i − X_j)`, "the Lipschitz bound on `E`, bounded speed of `Z_i^0`, and
Itô's formula give `dD_i ≤ [C_T D_i + C b(T)² + 6ν + C_T(1+|V_i|)|B_i|] ds + 2√(2ν)(V_i − V_i^0)·dW_i`.
By the one-particle second moment …, Doob's square inequality bounds the expected absolute
martingale maximum by `C_T(1+R)^4√ν`. eq:pairimpulse bounds the expectation of the local drift
term … Taking the time supremum, then expectation, and applying Gronwall yields eq:auxpath."

`rec_aux_path_particle` is this argument for one label `i`, for ANY continuous positive clip
threshold `b` with `b ≤ b_T` on `[0,T]` (the source reuses eq:auxpath for other thresholds, the corresponding source passage),
any jointly continuous `E` that is bounded (`M_E`) and `L_E`-Lipschitz in `x` on `[0,T]`, an a.s.
bounded launch velocity (`V₀`), and the two ordinary bounds of eq:pairimpulse as inputs `A₁`
(pair impulse, every `j ≠ i`, every `s ∈ [0,T]`) and `A₂` (second moment). The conclusion is

`E sup_{s≤T} |Z_i(s) − Z_i^0(s)|² ≤ e^{(2+L_E)T}((4b_T² + 6ν)T + 2(1+V₀+M_E T)A₁T
   + √(96νT(2A₂ + 2(V₀+M_E T)²)))`,

with `Z^0 = recRefPath` the Vlasov characteristics from the same initial state.

Proof structure: the solution is replaced by an everywhere-continuous adapted modification
(complete filtration), which is progressive, so `(s, ω) ↦ Y_s(ω)` and the drift are jointly
measurable (Fubini); Itô's formula (`HRS.ito_formula_additive`) for `g_i(Y − Z^0)`; the drift
inequality `drift_partSq_le`; the integrand is in the `L²` class with `∑_k|Φ^k|² ≤ 24ν|V_i −
V_i^0|²`, so the local integral is the `L²` integral and Doob's square inequality
(`HRS.bdg_two`) applies; pathwise Grönwall (`pathwise_le_ennreal`); Tonelli on `[0,T] × Ω`.
-/

namespace TerminalFieldCoulomb.Hierarchy

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- The Itô drift of `g_i(Y - Z⁰)` for `eq:aux` (the corresponding source passage). -/
theorem drift_partSq_le {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {a : ℝ} {b : ℝ → ℝ}
    {s : ℝ} (hbs : 0 < b s) {E : ℝ → Space → Space} {hE : IsLipSpaceField E} {LE bT Vm ν : ℝ}
    (hLE : 0 ≤ LE) (hVm : 0 ≤ Vm) (hEL : ∀ x x', ‖E s x - E s x'‖ ≤ LE * ‖x - x'‖)
    (hbT : b s ≤ bT) {y y₀ : PS N} {i : Fin N} (hv : ‖(recRefPath hE s y₀).2 i‖ ≤ Vm) :
    fderiv ℝ (fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2) (y - recRefPath hE s y₀)
        (auxDrift ψ ξ a b E N s y - recRefDrift hE s y₀) + 1 / 2 * (12 * ν) ≤
      (2 + LE) * (‖(y - recRefPath hE s y₀).1 i‖ ^ 2 + ‖(y - recRefPath hE s y₀).2 i‖ ^ 2) +
        (4 * bT ^ 2 + 6 * ν) + 2 * (1 + Vm) * (1 + ‖y.2 i‖) * ‖localPairForce ψ a N y.1 i‖ := by
  set z := recRefPath hE s y₀ with hz
  have hzv : (recRefDrift hE s y₀).1 i = z.2 i := rfl
  have hzx : (recRefDrift hE s y₀).2 i = E s (z.1 i) := rfl
  have hd1 : fderiv ℝ (fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2) (y - z)
      (auxDrift ψ ξ a b E N s y - recRefDrift hE s y₀) =
      2 * ⟪y.1 i - z.1 i, y.2 i - z.2 i⟫ + 2 * ⟪y.2 i - z.2 i,
        localPairForce ψ a N y.1 i + (E s (y.1 i) - E s (z.1 i)) + clipTerm ψ ξ a b E N s y.1 i⟫ := by
    rw [fderiv_partSq_apply]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, auxDrift, auxForce, hzv, hzx]
    congr 3
    abel
  have hq := drift_quad_le (dX := y.1 i - z.1 i) (dV := y.2 i - z.2 i)
    (B := localPairForce ψ a N y.1 i) (dE := E s (y.1 i) - E s (z.1 i))
    (c := clipTerm ψ ξ a b E N s y.1 i) (V := y.2 i) (bT := bT) hLE hVm
    (by simpa using hEL (y.1 i) (z.1 i))
    ((norm_clipTerm_le hξ hbs E a N y.1 i).trans (by linarith))
    (by have := norm_sub_le (y.2 i) (z.2 i); linarith)
  rw [hd1]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  linarith

set_option maxHeartbeats 1600000 in
/-- **One-particle form of eq:auxpath** (the corresponding source passage), for any clip threshold `b ≤ b_T` on
`[0, T]`; see the module docstring. -/
theorem rec_aux_path_particle [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    {ME LE bT V₀ ν T A₁ A₂ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hLE : 0 ≤ LE) (hME : 0 ≤ ME)
    (hV₀ : 0 ≤ V₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hEL : ∀ s ∈ Icc 0 T, ∀ x x', ‖E s x - E s x'‖ ≤ LE * ‖x - x'‖)
    (hbT : ∀ s ∈ Icc 0 T, b s ≤ bT)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) (hV : ∀ᵐ ω ∂P, ∀ j, ‖(Y₀ ω).2 j‖ ≤ V₀) (i : Fin N)
    (hPI : ∀ j, j ≠ i → ∀ s ∈ Icc 0 T,
      Integrable (fun ω => (1 + ‖(Y s ω).2 i‖) *
        ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖) P ∧
      ∫ ω, (1 + ‖(Y s ω).2 i‖) * ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖ ∂P ≤ A₁)
    (hM2 : ∀ s ∈ Icc 0 T, Integrable (fun ω => ‖(Y s ω).2 i‖ ^ 2) P ∧
      ∫ ω, ‖(Y s ω).2 i‖ ^ 2 ∂P ≤ A₂) :
    AEMeasurable (fun ω => ⨆ s ∈ Icc 0 T,
      ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
        ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2)) P ∧
    ∫⁻ ω, ⨆ s ∈ Icc 0 T, ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
        ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp ((2 + LE) * T) * ((4 * bT ^ 2 + 6 * ν) * T +
        2 * (1 + (V₀ + ME * T)) * A₁ * T +
        Real.sqrt (96 * ν * T * (2 * A₂ + 2 * (V₀ + ME * T) ^ 2)))) := by
  classical
  set Vm := V₀ + ME * T with hVm
  have hVm0 : 0 ≤ Vm := by positivity
  set σ := noiseVec N ν with hσ
  set g : PS N → ℝ := fun y => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2 with hg
  have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  -- the good event and a measurable null set containing its complement
  have hG : ∀ᵐ ω ∂P, τ ω = ⊤ ∧ (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω →
      IntegrableOn (fun s => auxDrift ψ ξ a b E N s (Y s ω)) (Icc 0 t) ∧
      Y t ω = Y₀ ω + (∫ s in Icc 0 t, auxDrift ψ ξ a b E N s (Y s ω)) +
        ∑ k, HRS.ofNNRealTime W t ω k • σ k) ∧ ∀ j, ‖(Y₀ ω).2 j‖ ≤ V₀ := by
    filter_upwards [hτ, hY.eq, hV] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨S, hSsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have hgood : ∀ ω, ω ∉ S → _ := fun ω hω => not_not.1 fun h => hω (hSsub h)
  have hSae : ∀ᵐ ω ∂P, ω ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  have hSℱ : ∀ t, MeasurableSet[ℱ t] S := fun t => hW.complete t S hSm hS0
  -- the everywhere-continuous adapted modification `Yt`
  set Yt : ℝ → Ω → PS N := fun t ω => if ω ∈ S then Y₀ ω else Y (max t 0) ω with hYtdef
  have hYinit : Y 0 = Y₀ := funext hY.init
  have hYt_ad : ∀ t, Measurable[ℱ t] (Yt t) := by
    intro t
    refine Measurable.ite (hSℱ t) (hY₀ t) ?_
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]; exact hY.adapted t
    · rw [max_eq_right (not_le.1 ht).le, hYinit]; exact hY₀ t
  have hYt_c : ∀ ω, Continuous fun t => Yt t ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [hYtdef, hω, ite_true]; exact continuous_const
    · simp only [hYtdef, hω, ite_false]
      have hτω : τ ω = ⊤ := (hgood ω hω).1
      have hco : ContinuousOn (fun s => Y s ω) (Ici 0) := by
        intro x hx
        have h1 := hY.cont ω (x + 1) (by simp at hx; linarith) (by simp [hτω])
        refine (h1 x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Iio (x + 1), isOpen_Iio, by simp,
          fun y hy => ⟨hy.2, hy.1.le⟩⟩
      exact hco.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hYt_m : ∀ t, Measurable (Yt t) := fun t => (hYt_ad t).mono (ℱ.le t) le_rfl
  have hYt_prog : IsProgressive ℱ Yt :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hYt_ad t).stronglyMeasurable) hYt_c).isProgressive
  have hYt_j : Measurable (Function.uncurry Yt) :=
    measurable_uncurry_of_continuous_of_measurable hYt_c hYt_m
  have hYt_eq : ∀ ω, ω ∉ S → ∀ t, 0 ≤ t → Yt t ω = Y t ω := fun ω hω t ht => by
    simp [hYtdef, hω, max_eq_left ht]
  have hYt_max : ∀ t ω, Yt (max t 0) ω = Yt t ω := fun t ω => by simp [hYtdef]
  have hYt0 : ∀ ω, Yt 0 ω = Y₀ ω := fun ω => by
    by_cases hω : ω ∈ S <;> simp [hYtdef, hω, hY.init]
  have hYt_ae : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, Yt t ω = Y t ω := fun t ht => by
    filter_upwards [hSae] with ω hω using hYt_eq ω hω t ht
  -- the difference process `D = Yt - Z⁰` and its drift
  set X : ℝ≥0 → Ω → PS N := fun t ω => Yt t ω - recRefPath hE t (Y₀ ω) with hXdef
  set bD : ℝ≥0 → Ω → PS N := fun r ω =>
    auxDrift ψ ξ a b E N r (Yt r ω) - recRefDrift hE r (Y₀ ω) with hbDdef
  have hRefm : Measurable fun p : ℝ × PS N => recRefPath hE p.1 p.2 :=
    (continuous_recRefPath hE).measurable
  have hRefDm : Measurable fun p : ℝ × PS N => recRefDrift hE p.1 p.2 :=
    (continuous_recRefDrift hE).measurable
  have hAm := measurable_auxDrift (N := N) hψ hξ ha hb hE.continuous
  have hXm : ∀ t, Measurable (X t) := fun t =>
    (hYt_m t).sub (hRefm.comp (measurable_const.prodMk hY₀m))
  have hX0 : X 0 = fun _ => 0 := by
    funext ω; simp [hXdef, hYt0, recRefPath_zero]
  have hX0m : ∀ t : ℝ, Measurable[ℱ t] (X 0) := fun t => by rw [hX0]; exact measurable_const
  have hcoe : ∀ s : ℝ, ((Real.toNNReal s : ℝ≥0) : ℝ) = max s 0 := Real.coe_toNNReal'
  have hbDe : HRS.ofNNRealTime bD = fun s ω =>
      auxDrift ψ ξ a b E N (max s 0) (Yt s ω) - recRefDrift hE (max s 0) (Y₀ ω) := by
    funext s ω; simp only [HRS.ofNNRealTime, hbDdef, hcoe, hYt_max]
  have hprogF : ∀ F : ℝ × PS N × PS N → PS N, Measurable F →
      IsProgressive ℱ (fun s ω => F (s, Yt s ω, Y₀ ω)) := by
    intro F hF i
    let _ : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (ℱ i)
    have h1 : Measurable fun p : Set.Iic i × Ω => ((p.1 : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    have h2 : Measurable fun p : Set.Iic i × Ω => Y₀ p.2 := (hY₀ i).comp measurable_snd
    exact hF.comp (h1.prodMk ((hYt_prog i).prodMk h2))
  have hbprog : IsProgressive ℱ (HRS.ofNNRealTime bD) := by
    rw [hbDe]
    exact hprogF (fun p => auxDrift ψ ξ a b E N (max p.1 0) p.2.1 - recRefDrift hE (max p.1 0) p.2.2)
      ((hAm.comp ((measurable_fst.max measurable_const).prodMk measurable_snd.fst)).sub
        (hRefDm.comp ((measurable_fst.max measurable_const).prodMk measurable_snd.snd)))
  have hXe : HRS.ofNNRealTime X = fun s ω => Yt s ω - recRefPath hE (max s 0) (Y₀ ω) := by
    funext s ω; simp only [HRS.ofNNRealTime, hXdef, hcoe, hYt_max]
  have hXprog : IsProgressive ℱ (HRS.ofNNRealTime X) := by
    rw [hXe]
    exact hprogF (fun p => p.2.1 - recRefPath hE (max p.1 0) p.2.2)
      (measurable_snd.fst.sub
        (hRefm.comp ((measurable_fst.max measurable_const).prodMk measurable_snd.snd)))
  -- integrability of the drift and the integrated equation, for good `ω`
  have hbDs : ∀ ω, ω ∉ S → ∀ s, 0 ≤ s →
      bD (Real.toNNReal s) ω = auxDrift ψ ξ a b E N s (Y s ω) - recRefDrift hE s (Y₀ ω) := by
    intro ω hω s hs
    simp only [hbDdef, hcoe, max_eq_left hs, hYt_eq ω hω s hs]
  have hRefDi : ∀ ω t, IntegrableOn (fun s => recRefDrift hE s (Y₀ ω)) (Icc 0 t) := fun ω t =>
    ((continuous_recRefDrift hE).comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
  have hAuxi : ∀ ω, ω ∉ S → ∀ t, 0 ≤ t →
      IntegrableOn (fun s => auxDrift ψ ξ a b E N s (Y s ω)) (Icc 0 t) := fun ω hω t ht =>
    ((hgood ω hω).2.1 t ht (by simp [(hgood ω hω).1])).1
  have hbint : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => bD (Real.toNNReal s) ω) (Icc 0 T) := by
    filter_upwards [hSae] with ω hω
    refine ((hAuxi ω hω T hT).sub (hRefDi ω T)).congr_fun (fun s hs => ?_) measurableSet_Icc
    exact (hbDs ω hω s hs.1).symm
  have hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      X t ω = X 0 ω + (∫ s in Icc (0 : ℝ) t, bD (Real.toNNReal s) ω) +
        ∑ k, (W t ω k - W 0 ω k) • σ k := by
    filter_upwards [hSae] with ω hω t htT
    have ht : (0 : ℝ) ≤ t := t.2
    obtain ⟨hint, hYt⟩ := (hgood ω hω).2.1 t ht (by simp [(hgood ω hω).1])
    have hI : ∫ s in Icc (0 : ℝ) t, bD (Real.toNNReal s) ω =
        (∫ s in Icc (0 : ℝ) t, auxDrift ψ ξ a b E N s (Y s ω)) -
          ∫ s in Icc (0 : ℝ) t, recRefDrift hE s (Y₀ ω) := by
      rw [← integral_sub hint (hRefDi ω t)]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs => hbDs ω hω s hs.1
    rw [hI, hX0]
    simp only [hXdef, hYt_eq ω hω t ht, hYt, recRefPath_eq_integral hE (Y₀ ω) ht, hW.zero,
      HRS.ofNNRealTime, Real.toNNReal_coe, Pi.zero_apply, sub_zero]
    abel
  -- Itô's formula for `g_i(D)`
  have hgC := contDiff_partSq (N := N) i
  have hf := HRS.isC12On_of_contDiff T Set.univ g hgC
  have hito := HRS.ito_formula_additive hW hT (fun _ x => g x) hf σ X hXm hX0m bD hbprog hbint hXeq
  set Φ := HRS.itoIntegrand T Set.univ (fun _ x => g x) (HRS.ofNNRealTime X) (fun _ _ => σ)
    with hΦdef
  have hΦprog : IsProgressive ℱ Φ :=
    HRS.isProgressive_itoIntegrand hf isClosed_univ subset_rfl hXprog (isProgressive_const ℱ σ)
  -- the martingale integrand: `∑_k |Φ^k|² ≤ 24 ν |V_i - V_i^0|²`
  have hΦpt : ∀ s ω, ∑ k, ‖Φ s ω k‖ₑ ^ 2 ≤ Set.indicator (Icc 0 T)
      (fun s => ENNReal.ofReal (24 * ν * ‖(HRS.ofNNRealTime X s ω).2 i‖ ^ 2)) s := by
    intro s ω
    by_cases hs : s ∈ Icc 0 T
    · rw [Set.indicator_of_mem hs]
      have hk : ∀ k, Φ s ω k = 2 * ⟪(HRS.ofNNRealTime X s ω).2 i, (σ k).2 i⟫ := by
        intro k
        simp only [hΦdef, HRS.itoIntegrand, Set.indicator_of_mem hs, Set.mem_ofPred_eq,
          Set.mem_univ, Set.indicator_of_mem]
        rw [show (fun x => g x) = g from rfl, hg, fderiv_partSq_apply]
        simp [hσ, noiseVec]
      have hk2 : ∀ k, ‖Φ s ω k‖ₑ ^ 2 ≤ ENNReal.ofReal
          (4 * ‖(HRS.ofNNRealTime X s ω).2 i‖ ^ 2 * ‖(σ k).2 i‖ ^ 2) := by
        intro k
        rw [hk k, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := abs_real_inner_le_norm ((HRS.ofNNRealTime X s ω).2 i) ((σ k).2 i)
        rw [Real.norm_eq_abs, abs_mul, mul_pow]
        have h0 := abs_nonneg ⟪(HRS.ofNNRealTime X s ω).2 i, (σ k).2 i⟫
        calc |(2 : ℝ)| ^ 2 * |⟪(HRS.ofNNRealTime X s ω).2 i, (σ k).2 i⟫| ^ 2
            ≤ 4 * (‖(HRS.ofNNRealTime X s ω).2 i‖ * ‖(σ k).2 i‖) ^ 2 := by
              rw [show |(2 : ℝ)| = 2 by norm_num]; nlinarith
          _ = _ := by ring
      calc ∑ k, ‖Φ s ω k‖ₑ ^ 2 ≤ ∑ k, ENNReal.ofReal
            (4 * ‖(HRS.ofNNRealTime X s ω).2 i‖ ^ 2 * ‖(σ k).2 i‖ ^ 2) :=
            Finset.sum_le_sum fun k _ => hk2 k
        _ = ENNReal.ofReal (∑ k, 4 * ‖(HRS.ofNNRealTime X s ω).2 i‖ ^ 2 * ‖(σ k).2 i‖ ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
        _ = _ := by
            rw [← Finset.mul_sum, hσ, sum_norm_sq_noiseVec_at hν i]; ring_nf
    · rw [Set.indicator_of_notMem hs]
      have : ∀ k, Φ s ω k = 0 := fun k => by
        simp [hΦdef, HRS.itoIntegrand, Set.indicator_of_notMem hs]
      simp [this]
  -- bounded speed of the reference characteristics (compact launch, bounded `E`)
  have hvref : ∀ ω, ω ∉ S → ∀ s ∈ Icc 0 T, ‖(recRefPath hE s (Y₀ ω)).2 i‖ ≤ Vm := by
    intro ω hω s hs
    have h1 := norm_flow_vel_le hE hEM (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) hs.1
    have h2 := (hgood ω hω).2.2 i
    have h3 : ME * s ≤ ME * T := mul_le_mul_of_nonneg_left hs.2 hME
    simp only [recRefPath, vel_phase] at h1 ⊢
    linarith
  have hXs : ∀ s ω, HRS.ofNNRealTime X s ω = Yt s ω - recRefPath hE (max s 0) (Y₀ ω) := by
    intro s ω; rw [hXe]
  set F : ℝ → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal (48 * ν * ‖(Yt s ω).2 i‖ ^ 2 + 48 * ν * Vm ^ 2) with hFdef
  have hFm : Measurable (Function.uncurry F) :=
    ENNReal.measurable_ofReal.comp ((((measurable_pi_apply i).comp
      (measurable_snd.comp hYt_j)).norm.pow_const 2).const_mul _ |>.add measurable_const)
  have hΦsq : ∀ ω, ω ∉ S → ∀ s, ∑ k, ‖Φ s ω k‖ₑ ^ 2 ≤ Set.indicator (Icc 0 T) (fun s => F s ω) s := by
    intro ω hω s
    refine (hΦpt s ω).trans ?_
    by_cases hs : s ∈ Icc 0 T
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hXs, max_eq_left hs.1]
      have h1 := hvref ω hω s hs
      simp only [Prod.snd_sub, Pi.sub_apply]
      have h2 := norm_sub_le ((Yt s ω).2 i) ((recRefPath hE s (Y₀ ω)).2 i)
      have h3 := norm_nonneg ((Yt s ω).2 i)
      have h4 := norm_nonneg ((Yt s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i)
      have h5 : ‖(Yt s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2 ≤
          2 * ‖(Yt s ω).2 i‖ ^ 2 + 2 * Vm ^ 2 := by
        have h6 : ‖(Yt s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ≤ ‖(Yt s ω).2 i‖ + Vm := by
          linarith
        nlinarith [sq_nonneg (‖(Yt s ω).2 i‖ - Vm), mul_le_mul h6 h6 h4 (by positivity)]
      nlinarith
    · simp [Set.indicator_of_notMem hs]
  have hFint : ∀ s ∈ Icc 0 T, ∫⁻ ω, F s ω ∂P ≤ ENNReal.ofReal (48 * ν * A₂ + 48 * ν * Vm ^ 2) := by
    intro s hs
    have hint : Integrable (fun ω => 48 * ν * ‖(Y s ω).2 i‖ ^ 2 + 48 * ν * Vm ^ 2) P :=
      ((hM2 s hs).1.const_mul _).add (integrable_const _)
    calc ∫⁻ ω, F s ω ∂P = ∫⁻ ω, ENNReal.ofReal (48 * ν * ‖(Y s ω).2 i‖ ^ 2 + 48 * ν * Vm ^ 2) ∂P :=
          lintegral_congr_ae (by filter_upwards [hYt_ae s hs.1] with ω hω; simp [hFdef, hω])
      _ = ENNReal.ofReal (∫ ω, 48 * ν * ‖(Y s ω).2 i‖ ^ 2 + 48 * ν * Vm ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add ((hM2 s hs).1.const_mul _) (integrable_const _), integral_const_mul,
            integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          have := (hM2 s hs).2
          have : 0 ≤ 48 * ν := by positivity
          nlinarith
  have hsq : ∀ T', HRS.sqIntegralOn P Φ T' ≤
      ENNReal.ofReal T * ENNReal.ofReal (48 * ν * A₂ + 48 * ν * Vm ^ 2) := by
    intro T'
    refine le_trans ?_ (lintegral_lintegral_Icc_le hFm hFint)
    refine lintegral_mono_ae ?_
    filter_upwards [hSae] with ω hω
    calc ∫⁻ s in Icc 0 T', ∑ k, ‖Φ s ω k‖ₑ ^ 2
        ≤ ∫⁻ s in Icc 0 T', Set.indicator (Icc 0 T) (fun s => F s ω) s :=
          lintegral_mono fun s => hΦsq ω hω s
      _ ≤ ∫⁻ s, Set.indicator (Icc 0 T) (fun s => F s ω) s := setLIntegral_le_lintegral _ _
      _ = ∫⁻ s in Icc 0 T, F s ω := lintegral_indicator measurableSet_Icc _
  have hΦL2 : HRS.IsProgressiveL2 P ℱ Φ :=
    ⟨hΦprog, fun T' => (hsq T').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top)⟩
  -- Doob's square inequality and `E sup |M| ≤ √(E sup |M|²)`
  set cM := Real.sqrt (96 * ν * T * (2 * A₂ + 2 * Vm ^ 2)) with hcM
  have hMsup : ∫⁻ ω, (⨆ t ∈ Icc (0 : ℝ) T, ‖HRS.itoIntegral P ℱ W Φ t ω‖ₑ) ∂P ≤
      ENNReal.ofReal cM := by
    refine lintegral_le_of_lintegral_sq_le (Real.sqrt_nonneg _) ?_
    refine (HRS.bdg_two hW hΦL2 T).trans ?_
    rw [Real.sq_sqrt (by positivity)]
    calc 4 * HRS.sqIntegralOn P Φ T ≤ 4 * (ENNReal.ofReal T *
          ENNReal.ofReal (48 * ν * A₂ + 48 * ν * Vm ^ 2)) := by gcongr; exact hsq T
      _ = _ := by
          rw [← ENNReal.ofReal_mul hT, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  -- the drift inequality (the corresponding source passage)
  set h : ℝ → Ω → ℝ := fun s ω => 2 * (1 + Vm) * (1 + ‖(Yt s ω).2 i‖) *
    ‖localPairForce ψ a N (Yt s ω).1 i‖ with hhdef
  have hhj : Measurable (Function.uncurry h) := by
    have hy := hYt_j
    refine (measurable_const.mul (measurable_const.add
      ((measurable_pi_apply i).comp (measurable_snd.comp hy)).norm)).mul ?_
    exact ((measurable_localPairForce hψ ha i).comp (measurable_fst.comp hy)).norm
  have hh0 : ∀ s ω, 0 ≤ h s ω := fun s ω => by positivity
  have hdle : ∀ ω, ω ∉ S → ∀ s ∈ Icc 0 T,
      HRS.itoDrift T (fun _ x => g x) (HRS.ofNNRealTime X) (HRS.ofNNRealTime bD) (fun _ _ => σ) s ω
        ≤ (2 + LE) * g (HRS.ofNNRealTime X s ω) + (4 * bT ^ 2 + 6 * ν) + h s ω := by
    intro ω hω s hs
    set y := Yt s ω with hy
    set z := recRefPath hE s (Y₀ ω) with hz
    have hXv : HRS.ofNNRealTime X s ω = y - z := by rw [hXs, max_eq_left hs.1]
    have hbv : HRS.ofNNRealTime bD s ω =
        auxDrift ψ ξ a b E N s y - recRefDrift hE s (Y₀ ω) := by
      rw [hbDe]; simp only [max_eq_left hs.1, hy]
    have hc2 : ∑ k, fderiv ℝ (fderiv ℝ (fun x => g x)) (HRS.ofNNRealTime X s ω) (σ k) (σ k) =
        12 * ν := by
      rw [show (fun x => g x) = g from rfl, hg]
      simp only [fderiv_fderiv_partSq_apply]
      have h0 : ∀ k, (σ k).1 i = 0 := fun k => by simp [hσ, noiseVec]
      simp only [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      rw [← Finset.mul_sum, hσ, sum_norm_sq_noiseVec_at hν i]; ring
    have hdw : derivWithin (fun _ : ℝ => g (HRS.ofNNRealTime X s ω)) (Icc 0 T) s = 0 := by simp
    simp only [HRS.itoDrift, hdw, hc2]
    rw [hXv, hbv, show (fun x => g x) = g from rfl, hg]
    have := drift_partSq_le hξ (hbpos s) hLE hVm0 (fun x x' => hEL s hs x x') (hbT s hs)
      (hvref ω hω s hs) (ν := ν) (a := a) (ψ := ψ) (y := y)
    simp only [hhdef, ← hy]
    linarith
  -- eq:pairimpulse: `E[(1+|V_i|)|B_i|] ≤ A₁`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hcard : ((Finset.univ.erase i).card : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
    have : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    calc _ ≤ (N : ℝ) * (N : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hhint : ∀ s ∈ Icc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂P ≤
      ENNReal.ofReal (2 * (1 + Vm) * A₁) := by
    intro s hs
    set G : Ω → ℝ := fun ω => 2 * (1 + Vm) * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      (1 + ‖(Y s ω).2 i‖) * ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖) with hGdef
    have hGi : Integrable G P := by
      refine (Integrable.const_mul ?_ _).const_mul _
      exact integrable_finsetSum _ fun j hj => (hPI j (Finset.ne_of_mem_erase hj) s hs).1
    have hle : ∀ᵐ ω ∂P, ENNReal.ofReal (h s ω) ≤ ENNReal.ofReal (G ω) := by
      filter_upwards [hYt_ae s hs.1] with ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hhdef, hGdef, hω]
      have hB : ‖localPairForce ψ a N (Y s ω).1 i‖ ≤ (N : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖ := by
        unfold localPairForce
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact norm_sum_le _ _
      calc 2 * (1 + Vm) * (1 + ‖(Y s ω).2 i‖) * ‖localPairForce ψ a N (Y s ω).1 i‖
          ≤ 2 * (1 + Vm) * (1 + ‖(Y s ω).2 i‖) * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
            ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖) := by gcongr
        _ = _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    calc ∫⁻ ω, ENNReal.ofReal (h s ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (G ω) ∂P := lintegral_mono_ae hle
      _ = ENNReal.ofReal (∫ ω, G ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun ω => by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hGdef]
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun j hj => (hPI j (Finset.ne_of_mem_erase hj) s hs).1]
          have h1 : ∑ j ∈ Finset.univ.erase i, ∫ ω, (1 + ‖(Y s ω).2 i‖) *
              ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖ ∂P ≤
              ∑ j ∈ Finset.univ.erase i, A₁ :=
            Finset.sum_le_sum fun j hj => (hPI j (Finset.ne_of_mem_erase hj) s hs).2
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ∫ ω, (1 + ‖(Y s ω).2 i‖) *
              ‖kernelLocal ψ a ((Y s ω).1 i - (Y s ω).1 j)‖ ∂P ≤ A₁ := by
            calc _ ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * A₁) := by gcongr
              _ = ((Finset.univ.erase i).card * (N : ℝ)⁻¹) * A₁ := by ring
              _ ≤ 1 * A₁ := by gcongr
              _ = A₁ := one_mul _
          have : 0 ≤ 2 * (1 + Vm) := by positivity
          nlinarith
  -- pathwise Grönwall, for almost every `ω`
  have hbT0 : 0 ≤ bT := (hbpos 0).le.trans (hbT 0 ⟨le_rfl, hT⟩)
  have hc0 : 0 ≤ 4 * bT ^ 2 + 6 * ν := by positivity
  have hK0 : 0 ≤ 2 + LE := by linarith
  set e := ENNReal.ofReal (Real.exp ((2 + LE) * T)) with he
  set I : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Icc 0 T, ENNReal.ofReal (h s ω) with hIdef
  set Ms : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ Icc (0 : ℝ) T, ‖HRS.itoIntegral P ℱ W Φ t ω‖ₑ with hMsdef
  have hloc := HRS.localItoIntegral_eq_itoIntegral hW hΦL2
  have hpw : ∀ᵐ ω ∂P, (⨆ s ∈ Icc 0 T, ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
      ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2)) ≤
      e * (ENNReal.ofReal ((4 * bT ^ 2 + 6 * ν) * T) + I ω + Ms ω) := by
    filter_upwards [hSae, hito, hloc] with ω hω hiω hlω
    have hu : ContinuousOn (fun s => g (HRS.ofNNRealTime X s ω)) (Icc 0 T) := by
      simp only [hXs]
      exact (hgC.continuous.comp ((hYt_c ω).sub ((continuous_recRefPath hE).comp
        ((continuous_id.max continuous_const).prodMk continuous_const)))).continuousOn
    have hheq : ∀ t ∈ Icc 0 T, g (HRS.ofNNRealTime X t ω) =
        (∫ s in Icc 0 t, HRS.itoDrift T (fun _ x => g x) (HRS.ofNNRealTime X)
          (HRS.ofNNRealTime bD) (fun _ _ => σ) s ω) + HRS.localItoIntegral P ℱ W Φ t ω := by
      intro t ht
      have h1 := hiω.2 ⟨t, ht.1⟩ ht.2
      have h0 : g (X 0 ω) = 0 := by simp [hX0, hg]
      simp only [h0, zero_add] at h1
      rw [HRS.ofNNRealTime, Real.toNNReal_of_nonneg ht.1]
      exact h1
    have hP := pathwise_le_ennreal hK0 hc0 hu (fun t _ => by positivity) hiω.1
      (hhj.comp (measurable_id.prodMk measurable_const)) (hh0 · ω) hheq (hdle ω hω)
    refine iSup₂_le fun s hs => ?_
    have hus : ‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
        ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2 = g (HRS.ofNNRealTime X s ω) := by
      rw [hXs, max_eq_left hs.1, hYt_eq ω hω s hs.1]; rfl
    rw [hus]
    refine (hP s hs).trans (le_of_eq ?_)
    simp only [hIdef, hMsdef, hlω]
    rfl
  have hQm : Measurable fun ω => ⨆ t ∈ Icc (0 : ℝ) T, ‖g (HRS.ofNNRealTime X t ω)‖ₑ := by
    refine HRS.measurable_iSup_Icc_enorm (fun t => ?_) (fun ω => ?_) T
    · simp only [hXs]
      exact hgC.continuous.measurable.comp ((hYt_m t).sub
        (hRefm.comp (measurable_const.prodMk hY₀m)))
    · simp only [hXs]
      exact hgC.continuous.comp ((hYt_c ω).sub ((continuous_recRefPath hE).comp
        ((continuous_id.max continuous_const).prodMk continuous_const)))
  have hmeas : AEMeasurable (fun ω => ⨆ s ∈ Icc 0 T,
      ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
        ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2)) P := by
    refine hQm.aemeasurable.congr ?_
    filter_upwards [hSae] with ω hω
    refine iSup_congr fun s => iSup_congr fun hs => ?_
    rw [Real.enorm_of_nonneg (by simp only [hg]; positivity)]
    congr 1
    rw [hXs, max_eq_left hs.1, hYt_eq ω hω s hs.1]; rfl
  refine ⟨hmeas, ?_⟩
  have hIm : Measurable I :=
    (ENNReal.measurable_ofReal.comp hhj).lintegral_prod_left'
  calc ∫⁻ ω, ⨆ s ∈ Icc 0 T, ENNReal.ofReal (‖(Y s ω).1 i - (recRefPath hE s (Y₀ ω)).1 i‖ ^ 2 +
        ‖(Y s ω).2 i - (recRefPath hE s (Y₀ ω)).2 i‖ ^ 2) ∂P
      ≤ ∫⁻ ω, e * (ENNReal.ofReal ((4 * bT ^ 2 + 6 * ν) * T) + I ω + Ms ω) ∂P :=
        lintegral_mono_ae hpw
    _ = e * (ENNReal.ofReal ((4 * bT ^ 2 + 6 * ν) * T) + (∫⁻ ω, I ω ∂P) + ∫⁻ ω, Ms ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have h1 := lintegral_add_left (μ := P) (f := fun ω => ENNReal.ofReal
          ((4 * bT ^ 2 + 6 * ν) * T) + I ω) (measurable_const.add hIm) Ms
        have h2 := lintegral_add_left (μ := P) (f := fun _ : Ω => ENNReal.ofReal
          ((4 * bT ^ 2 + 6 * ν) * T)) measurable_const I
        rw [h1, h2]
        simp [he]
    _ ≤ e * (ENNReal.ofReal ((4 * bT ^ 2 + 6 * ν) * T) +
          ENNReal.ofReal T * ENNReal.ofReal (2 * (1 + Vm) * A₁) + ENNReal.ofReal cM) := by
        gcongr
        exact lintegral_lintegral_Icc_le (F := fun s ω => ENNReal.ofReal (h s ω))
            (ENNReal.measurable_ofReal.comp hhj) hhint
    _ = _ := by
        rw [he, ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, hcM]
        congr 1
        ring

end TerminalFieldCoulomb.Hierarchy
