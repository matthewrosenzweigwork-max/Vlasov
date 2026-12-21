module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageDomination
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedMixture
public import KineticRiesz.Impl.LaneG.FailEntGoodMarg

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff
variable {d N : ℕ} {X : Type*} [MeasurableSpace X]

theorem klDiv_le_of_le_smul_pos {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : ℝ} (hA : 0 < A) (h : P ≤ ENNReal.ofReal A • Q) :
    klDiv P Q ≤ ENNReal.ofReal (Real.log A) := by
  have hm : ENNReal.ofReal A⁻¹ • P ≤ Q := by
    have h' : ENNReal.ofReal A⁻¹ • P ≤ ENNReal.ofReal A⁻¹ • (ENNReal.ofReal A • Q) := by
      intro S
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_right (h S) _
    rw [smul_smul,← ENNReal.ofReal_mul (inv_nonneg.2 hA.le),inv_mul_cancel₀ hA.ne',
      ENNReal.ofReal_one,one_smul] at h'
    exact h'
  simpa only [inv_inv] using klDiv_le_of_smul_le (inv_pos.2 hA) hm

theorem CompactStage.g_min_on_endpoint_support {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hfc : Continuous f) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ A.K, m ≤ f z := by
  rcases A.K.eq_empty_or_nonempty with hK | hK
  · exact ⟨1,one_pos,by simp [hK]⟩
  · obtain ⟨z,hz,hmin⟩ := A.hK.exists_isMinOn hK hfc.continuousOn
    exact ⟨f z,A.hKp hz,fun u hu => hmin hu⟩

theorem CompactStage.condEndLaw_dom_ref {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfm : Measurable f)
    {m B : ℝ} (hm : 0 < m) (hB : 0 < B) (hfK : ∀ z ∈ A.K, m ≤ f z)
    (w : PacketParams d A.L × Bool) (N : ℕ) (hP : A.successProb N w.1 ≠ 0)
    (hBcap : ∀ z, gZero G₀ A.ℓ w.1 z ≤ B) :
    A.condEndLaw hs hsd w N ≤
      ENNReal.ofReal ((B/m)^N/(A.successProb N w.1).toReal) • prodLaw f N := by
  let g := gZero G₀ A.ℓ w.1
  let E : Config d N ≃ᵐ Config d N :=
    (endFlowEquiv hs hsd (branchTime A.h w.2)).trans (branchConfig hd w.2 N)
  let p := A.successProb N w.1
  let R := ProbabilityTheory.cond (prodLaw g N) (A.jointEvent N)
  have hpr := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) N
  have hVal : A.condEndLaw hs hsd w N = R.map E := by
    unfold CompactStage.condEndLaw conditionedTransformedLaw
    rw [ite_eq_right (show prodLaw g N (A.jointEvent N) ≠ 0 from hP)]
    rfl
  rw [hVal]
  have hRc : R ≤ (p⁻¹ * ENNReal.ofReal (B^N)) • volume := by
    unfold R ProbabilityTheory.cond
    rw [← smul_smul]
    have hD : (prodLaw g N).restrict (A.jointEvent N) ≤ ENNReal.ofReal (B^N) • volume :=
      Measure.restrict_le_self.trans
        (prodLaw_le_volume_of_cap (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hB.le hBcap)
    change p⁻¹ • _ ≤ p⁻¹ • _
    intro D
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (hD D) _
  have hE : MeasurePreserving E volume volume := (branchConfig_measurePreserving hd w.2).comp
    (endFlow_measurePreserving hs hsd (branchTime A.h w.2))
  have hK : ∀ᵐ Z ∂R.map E, Z ∈ everyLabel N A.K := by
    rw [ae_map_iff E.measurable.aemeasurable]
    · have hB : ∀ᵐ Z ∂R, Z ∈ A.jointEvent N :=
        Measure.ae_smul_measure (ae_restrict_mem (A.jointEvent_measurable hs hsd N)) _
      filter_upwards [hB] with Z hZ
      intro i
      rcases w with ⟨w,b⟩
      cases b
      · exact hZ.1 i
      · change branchPhase hd true (endFlow d N s A.h Z i) ∈ A.K
        rw [branchPhase_apply]
        exact hZ.2 i
    · exact measurable_everyLabel A.hK.isClosed.measurableSet N
  have hD := prodLaw_ref_pos_dom_of_volume_dom hf hfm hm A.hK.isClosed.measurableSet hfK (map_to_volume_dom hE hRc) hK
  have hp : 0 < p.toReal := ENNReal.toReal_pos hP (measure_ne_top _ _)
  have hpt : p ≠ ⊤ := measure_ne_top (prodLaw g N) (A.jointEvent N)
  change R.map E ≤ ENNReal.ofReal ((B/m)^N/p.toReal) • prodLaw f N
  rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_toReal hpt,div_pow,
    ENNReal.ofReal_div_of_pos (pow_pos hm _),div_eq_mul_inv,div_eq_mul_inv]
  exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hD)

theorem weight_log_inv_le_one {p : ℝ} (hp : 0 < p) (_hp1 : p ≤ 1) :
    p * Real.log p⁻¹ ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hp)) hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
  linarith

theorem normalized_kl_of_condition_weights {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : ℕ) (hN : 0 < N) {p B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hB : 0 < B)
    (hDom : P ≤ ENNReal.ofReal (B^N/p) • Q) :
    ENNReal.ofReal p*((N:ℝ≥0∞)⁻¹ * klDiv P Q) ≤ ENNReal.ofReal (max 0 (Real.log B)+1) := by
  have hC := klDiv_le_of_le_smul_pos (div_pos (pow_pos hB _) hp) hDom
  rw [Real.log_div (pow_ne_zero _ hB.ne') hp.ne',Real.log_pow] at hC
  have hE : (0:ℝ) < N := by exact_mod_cast hN
  refine mul_le_mul_right (mul_le_mul_right hC _) _ |>.trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_inv_of_pos hE,← ENNReal.ofReal_mul (inv_nonneg.2 hE.le),
    ← ENNReal.ofReal_mul hp.le]
  apply ENNReal.ofReal_le_ofReal
  have h1 := weight_log_inv_le_one hp hp1
  have hPos : 0 ≤ p*Real.log p⁻¹ := mul_nonneg hp.le (Real.log_nonneg ((one_le_inv₀ hp).2 hp1))
  rw [Real.log_inv] at h1 hPos
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh : p*(-Real.log p)/(N:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hE,one_mul]
    linarith
  have hlog : p*Real.log B ≤ max 0 (Real.log B) :=
    (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) _) hp.le).trans
      (mul_le_of_le_one_left (le_max_left (0:ℝ) _) hp1)
  have he : p*((N:ℝ)⁻¹*((N:ℝ)*Real.log B-Real.log p)) =
      p*Real.log B + p*(-Real.log p)/(N:ℝ) := by field_simp; ring
  rw [he]
  linarith

end KineticRiesz.Impl.LaneH.SlowUltra
