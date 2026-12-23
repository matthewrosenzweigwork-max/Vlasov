module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyTensor
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyAveraged
public import KineticRiesz.Impl.LaneH.SlowUltra.BlockPhysical
public import Mathlib.Probability.Kernel.Composition.MeasureComp

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open scoped ENNReal BoundedContinuousFunction
variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem fixedBlockLaw_kl_le_ratio {f : Phase d → ℝ} (hf : IsProbDensity f) (hk : 0 < k)
    (P : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (P N)]
    (hPs : ∀ N, IsSymmetric (P N)) {N : ℕ} (hN : k ≤ N) :
    klDiv (fixedBlockLaw (k:=k) f P N) (prodLaw f k) ≤
      (((N/k:ℕ):ℝ≥0∞)⁻¹*(N:ℝ≥0∞))*((N:ℝ≥0∞)⁻¹ * klDiv (P N) (prodLaw f N)) := by
  have h0 : (((N/k:ℕ):ℝ≥0∞)) ≠ 0 := by exact_mod_cast (Nat.div_pos hN hk).ne'
  have hn0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (hk.trans_le hN).ne'
  rw [fixedBlockLaw,dite_eq_left hN]
  have h := mul_le_mul_right (div_times_block_kl_le (hPs N) hf hN) (((N/k:ℕ):ℝ≥0∞)⁻¹)
  rw [← mul_assoc,ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _),one_mul] at h
  rw [mul_assoc,← mul_assoc (N:ℝ≥0∞),ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top _),one_mul]
  exact h

/-- The frozen fixed-block entropy budget is inherited by the actual
endpoint mixture, not by an independent sample from its one-point law. -/
theorem fixedBlock_mixture_entropy_limit [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω] [Nonempty Ω]
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hk : 0 < k)
    (π : Measure Ω) [IsProbabilityMeasure π] (πn : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (πn n)]
    (κ : Kernel Ω (Config d k)) [IsMarkovKernel κ] (κn : ℕ → Kernel Ω (Config d k))
    [∀ n, IsMarkovKernel (κn n)]
    (hπ : ∀ n, πn n ≪ π)
    (hπL : Tendsto (fun n => ∫ w, |((πn n).rnDeriv π w).toReal-1| ∂π) atTop (𝓝 0))
    {g : Ω → Phase d → ℝ} {P : (N : ℕ) → Ω → Measure (Config d N)}
    [∀ N w, IsProbabilityMeasure (P N w)]
    (hPs : ∀ N w, IsSymmetric (P N w))
    (hκn : ∀ n w, κn n w = fixedBlockLaw (k:=k) f (fun N => P N w) n)
    (hκ : ∀ᵐ w ∂π, κ w = prodLaw (g w) k)
    (hPoint : ∀ᵐ w ∂π, IsProbDensity (g w) ∧ klDiv (densMeas (g w)) (densMeas f) ≠ ∞ ∧
      (∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun N : ℕ =>
        if hn : 0 < N then ∫ z, ψ z ∂(P N w).map (Function.eval ⟨0,hn⟩) else 0) atTop
        (𝓝 (∫ z, ψ z ∂densMeas (g w)))) ∧
      Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv (P N w) (prodLaw f N)) atTop
        (𝓝 (klDiv (densMeas (g w)) (densMeas f))))
    (hAvg : Tendsto (fun N : ℕ => ∫⁻ w, (N:ℝ≥0∞)⁻¹ * klDiv (P N w) (prodLaw f N) ∂πn N) atTop
      (𝓝 (∫⁻ w, klDiv (densMeas (g w)) (densMeas f) ∂π)))
    (hAvgFin : (∫⁻ w, klDiv (densMeas (g w)) (densMeas f) ∂π) ≠ ∞) :
    limsup (fun N => klDiv ((πn N ⊗ₘ κn N).snd) (prodLaw f k)) atTop ≤
      klDiv ((π ⊗ₘ κ).snd) (prodLaw f k) := by
  let Q := prodLaw f k
  have hQ : IsProbabilityMeasure Q := LaneE.prodLaw_isProbabilityMeasure hf k
  let J : ProbabilityMeasure (Ω × Config d k) := ⟨π ⊗ₘ κ,inferInstance⟩
  let Jn (N : ℕ) : ProbabilityMeasure (Ω × Config d k) := ⟨πn N ⊗ₘ κn N,inferInstance⟩
  have hκL : ∀ᵐ w ∂π, ∀ ψ : Config d k →ᵇ ℝ, Tendsto (fun N => ∫ z, ψ z ∂κn N w) atTop
      (𝓝 (∫ z, ψ z ∂κ w)) := by
    filter_upwards [hκ,hPoint] with w hw ⟨hgw,hfin,hfirst,hentropy⟩
    rw [hw]
    simp_rw [hκn]
    exact fixedBlockLaw_tendsto_of_specificEntropy hk hf hgw (fun N => P N w)
      (fun N => hPs N w) hfin hfirst hentropy
  have hJ : Tendsto Jn atTop (𝓝 J) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    (kernel_joint_narrow π πn κ κn hπ hπL hκL)
  have hklW : ∀ᵐ w ∂π, klDiv (κ w) Q = (k:ℝ≥0∞)*klDiv (densMeas (g w)) (densMeas f) := by
    filter_upwards [hκ,hPoint] with w hw hw'
    have hF := LaneE.densMeas_isProbabilityMeasure hf
    have hG := LaneE.densMeas_isProbabilityMeasure hw'.1
    rw [hw]
    exact klDiv_tensor_fin (densMeas (g w)) (densMeas f) k
  have hAc : ∀ᵐ w ∂π, κ w ≪ Q := by
    filter_upwards [hklW,hPoint] with w hw h
    exact (klDiv_ne_top_iff.1 (hw ▸ (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h.2.1.lt_top).ne)).1
  let C := ∫⁻ w, klDiv (densMeas (g w)) (densMeas f) ∂π
  have hC : klDiv (J : Measure (Ω × Config d k)) ((J : Measure (Ω × Config d k)).fst.prod Q) = (k:ℝ≥0∞)*C := by
    change klDiv (π ⊗ₘ κ) ((π ⊗ₘ κ).fst.prod Q) = _
    rw [Measure.fst_compProd,klDiv_joint_eq_conditional_average_of_ac π κ Q hAc,
      lintegral_congr_ae hklW,lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  have hfin : klDiv (J : Measure (Ω × Config d k))
      ((J : Measure (Ω × Config d k)).fst.prod (J : Measure (Ω × Config d k)).snd) ≠ ∞ := by
    have hle := le_add_left (a := klDiv (J : Measure (Ω × Config d k))
      ((J : Measure (Ω × Config d k)).fst.prod (J : Measure (Ω × Config d k)).snd)) le_rfl
      (b := klDiv (J : Measure (Ω × Config d k)).snd Q)
    rw [← klDiv_mixture_split (J : Measure (Ω × Config d k)) Q,hC] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hAvgFin.lt_top)).ne
  refine entropy_joint_limsup_debit J Jn Q hJ hfin ?_
  rw [hC]
  let a := fun N : ℕ => (((N/k : ℕ):ℝ≥0∞)⁻¹ * (N:ℝ≥0∞))
  let V := fun N : ℕ => ∫⁻ w, (N:ℝ≥0∞)⁻¹*klDiv (P N w) (prodLaw f N) ∂πn N
  have hL : Tendsto (fun N => a N*V N) atTop (𝓝 ((k:ℝ≥0∞)*C)) :=
    ENNReal.Tendsto.mul (tendsto_div_block_ratio hk) (Or.inr hAvgFin) hAvg (Or.inr (ENNReal.natCast_ne_top _))
  rw [← hL.limsup_eq]
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x:=0) (fun _ => bot_le))
    ⟨∞,Eventually.of_forall (fun _ => le_top)⟩
  filter_upwards [eventually_ge_atTop k] with N hN
  change klDiv (πn N ⊗ₘ κn N) ((πn N ⊗ₘ κn N).fst.prod Q) ≤ a N*V N
  rw [Measure.fst_compProd,← lintegral_const_mul' _ _ (by
    have h0 : (((N/k:ℕ):ℝ≥0∞)) ≠ 0 := by exact_mod_cast (Nat.div_pos hN hk).ne'
    exact (ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 h0).lt_top (ENNReal.natCast_lt_top _)).ne)]
  apply klDiv_joint_le_conditional_average
  filter_upwards with w
  rw [hκn]
  exact fixedBlockLaw_kl_le_ratio hf hk (fun n => P n w) (fun n => hPs n w) hN

end KineticRiesz.Impl.LaneH.SlowUltra
