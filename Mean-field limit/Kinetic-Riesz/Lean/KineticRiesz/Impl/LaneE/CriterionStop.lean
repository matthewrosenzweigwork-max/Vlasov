module

public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Impl.LaneE.CriterionChain
public import KineticRiesz.Frozen.Shared.logDerivAlong
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# prop:criterion, #survivor and #stopping (measure form): generic pieces (l.995-1030)

* `logDerivAlong_eq_div`: the `{Q = 0}` convention of `logDerivAlong` agrees with real division by zero.
* `stopSet`: the closed space-time stopping set `{(s, W) : θ·Q(0,W) ≤ Q(s', Y s' W) and IsSep R (Y s' W) for
  s' ∈ [0,s]}` (the stopping rule acts on `u = Q(·, Y · W)`, inside PRD-23).
* `survivor_tonelli`: eq:survivor integrated in time (Tonelli plus measure preservation).
* `flow_eq_of_sep`, `stopSet_mono`: truncation levels agree while separated, so all events increase with the level.
Consumers: CriterionInterval (`interval_bound`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_config isAddHaarMeasure_volume_rconfig

theorem logDerivAlong_eq_div (F : Config d N → Config d N) (Q : ℝ → Config d N → ℝ) (t : ℝ)
    (Z : Config d N) :
    logDerivAlong F Q t Z =
      fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Z) (1, F Z) / Q t Z := by
  unfold logDerivAlong
  split_ifs with h
  · rw [h, div_zero]
  · rfl

theorem measurable_pairField (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) :
    Measurable (pairField (N := N) c K) := by
  have hK : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [pairField]
  refine (measurable_pi_apply i).snd.prodMk (Measurable.const_smul ?_ c)
  exact Finset.measurable_sum _ fun j _ =>
    hK.comp ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst)

theorem measurable_fderiv_apply_field (Q' : ℝ × Config d N → ℝ) {F : Config d N → Config d N}
    (hF : Measurable F) : Measurable fun p : ℝ × Config d N => fderiv ℝ Q' p (1, F p.2) := by
  have h1 : Measurable fun p : ℝ × Config d N => (fderiv ℝ Q' p, ((1 : ℝ), F p.2)) :=
    (measurable_fderiv ℝ Q').prodMk (measurable_const.prodMk (hF.comp measurable_snd))
  exact (isBoundedBilinearMap_apply.continuous.measurable).comp h1

/-- The space-time stopping set (time rescaled to `r ∈ [0,1]`, which makes it visibly closed). -/
def stopSet (Q : ℝ → Config d N → ℝ) (Y : ℝ → Config d N → Config d N) (R θ : ℝ) :
    Set (ℝ × Config d N) :=
  {p | 0 ≤ p.1 ∧ ∀ r ∈ Icc (0 : ℝ) 1, θ * Q 0 p.2 ≤ Q (r * p.1) (Y (r * p.1) p.2) ∧
    IsSep R (Y (r * p.1) p.2)}

theorem mem_stopSet_iff {Q : ℝ → Config d N → ℝ} {Y : ℝ → Config d N → Config d N} {R θ : ℝ}
    {p : ℝ × Config d N} :
    p ∈ stopSet Q Y R θ ↔ 0 ≤ p.1 ∧ ∀ s ∈ Icc (0 : ℝ) p.1, θ * Q 0 p.2 ≤ Q s (Y s p.2) ∧
      IsSep R (Y s p.2) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun s hs => ?_⟩
    rcases h0.eq_or_lt with h0' | h0'
    · have hs0 : s = 0 := le_antisymm (h0' ▸ hs.2) hs.1
      have := h 0 ⟨le_rfl, zero_le_one⟩
      rw [hs0]; simpa only [zero_mul] using this
    · have := h (s / p.1) ⟨div_nonneg hs.1 h0, (div_le_one h0').2 hs.2⟩
      rwa [div_mul_cancel₀ s h0'.ne'] at this
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun r hr => h _ ⟨mul_nonneg hr.1 h0, mul_le_of_le_one_left h0 hr.2⟩⟩

theorem isClosed_stopSet {Q : ℝ → Config d N → ℝ} {Y : ℝ → Config d N → Config d N} (R θ : ℝ)
    (hQ : Continuous fun p : ℝ × Config d N => Q p.1 p.2)
    (hY : Continuous fun p : ℝ × Config d N => Y p.1 p.2) : IsClosed (stopSet Q Y R θ) := by
  have : stopSet Q Y R θ = {p : ℝ × Config d N | 0 ≤ p.1} ∩
      ⋂ r ∈ Icc (0 : ℝ) 1, ({p : ℝ × Config d N | θ * Q 0 p.2 ≤ Q (r * p.1) (Y (r * p.1) p.2)} ∩
        (fun p : ℝ × Config d N => Y (r * p.1) p.2) ⁻¹' {Z | IsSep R Z}) := by
    ext p
    simp only [stopSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [this]
  refine (isClosed_le continuous_const continuous_fst).inter (isClosed_biInter fun r _ => ?_)
  have hm : Continuous fun p : ℝ × Config d N => (r * p.1, p.2) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hY' : Continuous fun p : ℝ × Config d N => Y (r * p.1) p.2 := hY.comp hm
  refine IsClosed.inter (isClosed_le ?_ ?_) ((isClosed_isSep R).preimage hY')
  · exact continuous_const.mul (hQ.comp ((continuous_const.prodMk continuous_snd)))
  · exact hQ.comp ((continuous_const.mul continuous_fst).prodMk hY')

/-- eq:survivor integrated in time: Tonelli, the pointwise density comparison on the stopping set, and
measure preservation of `Y s`. -/
theorem survivor_tonelli {b : ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞) (Y : ℝ → Config d N → Config d N)
    (hYm : Measurable fun p : ℝ × Config d N => Y p.1 p.2)
    (hmp : ∀ s ∈ Icc (0 : ℝ) b, MeasurePreserving (Y s) volume volume)
    (ρ : ℝ → Config d N → ℝ) (hρm : ∀ s ∈ Icc (0 : ℝ) b, Measurable (ρ s)) (hρ0 : Measurable (ρ 0))
    (S : Set (ℝ × Config d N)) (hS : MeasurableSet S)
    (hsurv : ∀ s ∈ Icc (0 : ℝ) b, ∀ W, (s, W) ∈ S →
      ENNReal.ofReal (ρ 0 W) ≤ c * ENNReal.ofReal (ρ s (Y s W)))
    (φ : ℝ × Config d N → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ W, (∫⁻ s in Icc (0 : ℝ) b, S.indicator (fun p => φ (p.1, Y p.1 p.2)) (s, W)) *
        ENNReal.ofReal (ρ 0 W) ≤
      c * ∫⁻ s in Icc (0 : ℝ) b, ∫⁻ Z, φ (s, Z) * ENNReal.ofReal (ρ s Z) := by
  set g : ℝ × Config d N → ℝ≥0∞ := fun p =>
    S.indicator (fun p => φ (p.1, Y p.1 p.2)) p * ENNReal.ofReal (ρ 0 p.2) with hg_def
  have hg : Measurable g :=
    ((hφ.comp (measurable_fst.prodMk hYm)).indicator hS).mul
      (ENNReal.measurable_ofReal.comp (hρ0.comp measurable_snd))
  have h1 : ∀ W, (∫⁻ s in Icc (0 : ℝ) b, S.indicator (fun p => φ (p.1, Y p.1 p.2)) (s, W)) *
      ENNReal.ofReal (ρ 0 W) = ∫⁻ s in Icc (0 : ℝ) b, g (s, W) := fun W => by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun W s => g (s, W))
    (by exact (hg.comp measurable_swap).aemeasurable)]
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  have hmeas : Measurable fun Z => φ (s, Z) * ENNReal.ofReal (ρ s Z) :=
    (hφ.comp (measurable_const.prodMk measurable_id)).mul
      (ENNReal.measurable_ofReal.comp (hρm s hs))
  rw [← (hmp s hs).lintegral_comp hmeas, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun W => ?_
  simp only [hg_def]
  by_cases hp : (s, W) ∈ S
  · rw [indicator_of_mem hp]
    calc φ (s, Y s W) * ENNReal.ofReal (ρ 0 W)
        ≤ φ (s, Y s W) * (c * ENNReal.ofReal (ρ s (Y s W))) := by
          gcongr; exact hsurv s hs W hp
      _ = c * (φ (s, Y s W) * ENNReal.ofReal (ρ s (Y s W))) := by ring
  · rw [indicator_of_notMem hp, zero_mul]; exact zero_le

/-- Truncation levels agree while the lower level stays separated. -/
theorem flow_eq_of_sep (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {H : ℝ}
    (Y : ℕ → ℝ → Config d N → Config d N) (hY0 : ∀ n W, Y n 0 W = W)
    (hYd : ∀ n W, ∀ t ∈ Icc (0 : ℝ) H, HasDerivWithinAt (fun u => Y n u W)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y n t W)) (Icc 0 H) t)
    (hYc : ∀ n, Continuous fun p : ℝ × Config d N => Y n p.1 p.2)
    {n n' : ℕ} (hnn : n ≤ n') {W : Config d N} {t : ℝ} (htH : t ≤ H)
    (hsep : ∀ u ∈ Icc (0 : ℝ) t, IsSep ((n : ℝ) + 1) (Y n u W)) :
    ∀ u ∈ Icc (0 : ℝ) t, Y n u W = Y n' u W := by
  have hR1 : (1 : ℝ) ≤ (n' : ℝ) + 1 := by have := n'.cast_nonneg (α := ℝ); linarith
  have hRn : (0 : ℝ) < (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hRn' : (0 : ℝ) < (n' : ℝ) + 1 := zero_lt_one.trans_le hR1
  have hle : (n : ℝ) + 1 ≤ (n' : ℝ) + 1 := by
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn
    linarith
  obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨L, hL⟩ := pairField_truncK_lipschitz (N := N) c hL₀
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right htH
  have hcont : ∀ m : ℕ, ContinuousOn (fun u => Y m u W) (Icc 0 t) := fun m =>
    ((hYc m).comp (continuous_id.prodMk continuous_const)).continuousOn
  refine truncODE_eqOn c hL (hcont n) (hcont n') (fun u hu => ?_)
    (fun u hu => (hYd n' W u (hsub hu)).mono hsub) (by rw [hY0, hY0])
  have h1 := (hYd n W u (hsub hu)).mono hsub
  rwa [pairField_truncK_eq hRn c K (hsep u hu),
    ← pairField_truncK_eq hRn' c K (IsSep.mono hRn.le hle (hsep u hu))] at h1

/-- The stopping set increases with the truncation level, and on it the trajectories agree. -/
theorem stopSet_mono (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {H : ℝ}
    (Y : ℕ → ℝ → Config d N → Config d N) (hY0 : ∀ n W, Y n 0 W = W)
    (hYd : ∀ n W, ∀ t ∈ Icc (0 : ℝ) H, HasDerivWithinAt (fun u => Y n u W)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y n t W)) (Icc 0 H) t)
    (hYc : ∀ n, Continuous fun p : ℝ × Config d N => Y n p.1 p.2)
    (Q : ℝ → Config d N → ℝ) (θ : ℝ) {n n' : ℕ} (hnn : n ≤ n') {p : ℝ × Config d N}
    (hpH : p.1 ≤ H) (hp : p ∈ stopSet Q (Y n) ((n : ℝ) + 1) θ) :
    p ∈ stopSet Q (Y n') ((n' : ℝ) + 1) θ ∧ ∀ u ∈ Icc (0 : ℝ) p.1, Y n u p.2 = Y n' u p.2 := by
  rw [mem_stopSet_iff] at hp ⊢
  have hRn : (0 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hle : (n : ℝ) + 1 ≤ (n' : ℝ) + 1 := by
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn
    linarith
  have heq := flow_eq_of_sep c hK2 hKb hs Y hY0 hYd hYc hnn hpH fun u hu => (hp.2 u hu).2
  refine ⟨⟨hp.1, fun u hu => ?_⟩, heq⟩
  rw [← heq u hu]
  exact ⟨(hp.2 u hu).1, IsSep.mono hRn hle (hp.2 u hu).2⟩

end KineticRiesz.Impl.LaneE.Criterion
