module
public import KineticRiesz.Impl.LaneH.SlowUltra.BranchEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactTimeAt
public import KineticRiesz.Impl.LaneH.SlowUltra.MixObservation
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open KineticRiesz.Impl.LaneD Filter Topology
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem integrable_test_dens {g : Phase d → ℝ} (hg : IsProbDensity g) {φ : Pos d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => φ z.1 * g z) := by
  obtain ⟨R,hR⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  refine (hg.2.1.norm.const_mul (max R 0)).mono'
    ((hφ.comp continuous_fst).aestronglyMeasurable.mul hg.2.1.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  by_cases hz : z.1 ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right ((hR _ hz).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero,zero_mul]; positivity

theorem normalized_terminal_le {g : Phase d → ℝ} (hg : IsProbDensity g)
    {ψ χ : Pos d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, χ x ≤ 1) (a : ℝ) :
    (∫ z, (a*ψ z.1 + χ z.1/2)*g z) ≤ 1/2 + a * ∫ z, ψ z.1*g z := by
  have hL := integrable_test_dens hg hψ hψc
  have hR := integrable_test_dens hg hχ hχc
  have hχg : ∫ z, χ z.1 * g z ≤ 1 := by
    rw [← hg.2.2]
    exact integral_mono hR hg.2.1 (fun z => by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ1 z.1) (hg.1 z))
  simp_rw [add_mul,mul_assoc,div_mul_eq_mul_div]
  rw [integral_add (hL.const_mul _) (hR.div_const _),integral_const_mul,integral_div]
  linarith

/-- The product-law arm of the compact-life dichotomy uses the exact
same Gavg-stage family and a rigorously common observation time. The
limit is defined using finite-particle observations, not a new joint
measurability premise for the chosen continuum solvers. -/
theorem compact_stage_limit {s T ε : ℝ} (hd : 3 ≤ d) (hs : 0 < s) (hT : 0 < T)
    (hlife : EqLifeRange d s) (hε : 0 ≤ ε) {f G₀ : Phase d → ℝ} (hG : IsProbDensity G₀)
    {k : ℕ} (t : CompactStage (by omega : 2 ≤ d) s f G₀ k ε)
    {ψ χ φ : Pos d → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) (hψc : HasCompactSupport ψ)
    (hodd : ∀ x, ψ (swapFirstTwo (by omega : 2 ≤ d) x) = -ψ x)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, χ x ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hφ : φ = fun x => a*ψ x + χ x/2)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hPOC : ∀ (g : Phase d → ℝ) (F : ℝ → Phase d → ℝ),
      IsProbDensity g → ContDiff ℝ ∞ g → HasCompactSupport g → IsUniqueSmoothSol s g 0 T F →
      Tendsto (productMeanAt s hT.le (fun z => φ z.1) g) atTop (𝓝 (∫ z, φ z.1 * F T z))) :
    ∃ m : ℝ, m ≤ 1/2 + a*(L:ℝ)*t.h*(1 + 2*(vlasovEnergy s f + 2*ε)) ∧
      Tendsto (fun N => ∫ Z, particleTestAt s hT.le (fun z => φ z.1) N Z
        ∂(mixtureProduct (t.π.prod fairBool) (gBr (by omega : 2 ≤ d) t.sol t.h) N)) atTop (𝓝 m) := by
  have hsd : s < d := by linarith [hlife.2.trans (min_le_left _ _)]
  let hd₂ : 2 ≤ d := by omega
  let μ := t.π.prod fairBool
  have : IsProbabilityMeasure t.π := t.hπ
  have : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let g := gBr hd₂ t.sol t.h
  have hg := measurable_g_joint hd₂ t.hpos.le t.hsolM
  have hprob : ∀ᵐ w ∂μ, IsProbDensity (g w) :=
    endpoint_branch_probability hd₂ hs hsd t.hpos t.π
      (ae_of_all _ fun w => G4b.isProbDensity_gZero t.hL hG t.hℓ w) t.hsol
  let obs := fun n w => productMeanAt s hT.le (fun z => φ z.1) (g w) n
  let M : PacketParams d t.L × Bool → ℝ := fun w => limUnder atTop (fun n => obs n w)
  let E : PacketParams d t.L → ℝ := fun w => vlasovEnergy s (t.sol w (-t.h))
  have hφc : Continuous φ := by rw [hφ]; exact (continuous_const.mul hψ.continuous).add (hχ.div_const _)
  have hφm : Measurable (fun z : Phase d => φ z.1) := (hφc.comp continuous_fst).measurable
  have hφb (z : Phase d) : ‖φ z.1‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 _).1]; exact (hφ01 _).2
  have hPair : ∀ᵐ w ∂t.π, (∀ b : Bool, Tendsto (fun n => obs n (w,b)) atTop (𝓝 (M (w,b)))) ∧
      (M (w,false) + M (w,true))/2 ≤ 1/2 + a*(L:ℝ)*t.h*(1 + 2*E w) := by
    filter_upwards [t.hsol,t.hKs] with w hw hwK
    let h := t.h
    let u := t.sol w
    let g₀ := gZero G₀ t.ℓ w
    have hg₀ : IsProbDensity g₀ := G4b.isProbDensity_gZero t.hL hG t.hℓ w
    have hL : -h ∈ Icc (-h) h := ⟨le_rfl,by have := t.hpos; dsimp [h]; linarith⟩
    have hR : h ∈ Icc (-h) h := ⟨hL.2,le_rfl⟩
    have hhh : -h < h := by have := t.hpos; dsimp [h]; linarith
    have hpl := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀
      hhh (neg_nonpos.mpr t.hpos.le) t.hpos.le hw.1 (-h) hL
    have hpr := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀
      hhh (neg_nonpos.mpr t.hpos.le) t.hpos.le hw.1 h hR
    have hSL := SpatialDecay.contDiff_slice hL hw.1.smooth
    have hSR := (SpatialDecay.contDiff_slice hR hw.1.smooth).comp (phaseIso (swapIso hd₂)).contDiff
    have hKL : HasCompactSupport (u (-h)) := t.hK.of_isClosed_subset isClosed_closure hwK.1
    have hKR : HasCompactSupport (fun z => u h (swapPhase hd₂ z)) :=
      t.hK.of_isClosed_subset isClosed_closure hwK.2
    obtain ⟨Fm,Fp,hm,hp,hCan⟩ := compact_branch_cancellation_at hd hs hlife t.hpos hT hg₀ hw.1 hKL hψ hodd
    have hP₀ := hPOC _ _ hpl hSL hKL hm
    have hP₁ := hPOC _ _ (isProbDensity_swap hd₂ hpr) hSR hKR hp
    have h₀ : Tendsto (fun n => obs n (w,false)) atTop (𝓝 (∫ z, φ z.1 * Fm T z)) := by
      simpa [obs,g,gBr,u,h] using hP₀
    have h₁ : Tendsto (fun n => obs n (w,true)) atTop (𝓝 (∫ z, φ z.1 * Fp T z)) := by
      simpa [obs,g,gBr,u,h] using hP₁
    have hm₀ : M (w,false) = ∫ z, φ z.1 * Fm T z := h₀.limUnder_eq
    have hm₁ : M (w,true) = ∫ z, φ z.1 * Fp T z := h₁.limUnder_eq
    constructor
    · intro b; cases b
      · rwa [hm₀]
      · rwa [hm₁]
    · have hpm := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hpl hT le_rfl hT.le hm.1 T ⟨hT.le,le_rfl⟩
      have hpp := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) (isProbDensity_swap hd₂ hpr) hT le_rfl hT.le hp.1 T ⟨hT.le,le_rfl⟩
      rw [hm₀,hm₁,hφ]
      have b₀ := normalized_terminal_le hpm hψ.continuous hψc hχ hχc hχ1 a
      have b₁ := normalized_terminal_le hpp hψ.continuous hψc hχ hχc hχ1 a
      rw [add_assoc,← energy_eq_phase_integrals hs hSL.continuous.measurable hpl.1] at hCan
      have hN : ((∫ z, ψ z.1 * Fm T z) + ∫ z, ψ z.1 * Fp T z)/2 ≤
          (L:ℝ)*t.h*(1+2*E w) := (le_abs_self _).trans (by simpa only [E,h,u,add_assoc] using hCan)
      nlinarith [mul_le_mul_of_nonneg_left hN ha]
  have hM : ∀ᵐ w ∂μ, Tendsto (fun n => obs n w) atTop (𝓝 (M w)) :=
    ((Measure.quasiMeasurePreserving_fst (μ := t.π) (ν := fairBool)).ae hPair).mono
      fun w hw => hw.1 w.2
  obtain ⟨hMeas,hLim⟩ := mixtureProduct_observation_limit hs.le hT.le hφm zero_le_one hφb μ (g := g) hg hprob hM
  have hMB : ∀ᵐ w ∂μ, ‖M w‖ ≤ 1 := by
    filter_upwards [hM,hprob] with w hw hW
    exact le_of_tendsto hw.norm (Eventually.of_forall fun n => productMeanAt_norm hT.le zero_le_one hφb hW n)
  have hMI : Integrable M μ := (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable hMB
  refine ⟨∫ w, M w ∂μ,?_,hLim⟩
  obtain ⟨hEI',hE⟩ := t.averaged_leftEnergy hε
  have hEI : Integrable E t.π := hEI'
  let C := a*(L:ℝ)*t.h
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg ha L.coe_nonneg) t.hpos.le
  have hEi0 : Integrable (fun w => 1+2*E w) t.π := (integrable_const _).add (hEI.const_mul _)
  have hEi : Integrable (fun w => 1/2 + C*(1+2*E w)) t.π :=
    (integrable_const _).add (hEi0.const_mul C)
  rw [integral_fairBool_pair t.π hMI]
  calc
    _ ≤ ∫ w, 1/2 + C*(1+2*E w) ∂t.π := by
      refine integral_mono_ae ?_ hEi (hPair.mono fun _ hw => hw.2)
      have he := hMI.integral_prod_left
      refine he.congr ?_
      filter_upwards [hMI.prod_right_ae] with w hw
      simp only [integral_fintype hw,measureReal_def,fairBool,ProbabilityTheory.uniformOn_univ,
        Measure.count_singleton,Fintype.card_bool,smul_eq_mul,Fintype.univ_bool,Finset.mem_singleton,
        Bool.true_eq_false,not_false_eq_true,Finset.sum_insert,Finset.sum_singleton]
      norm_num; ring
    _ = 1/2 + C*(1+2*(∫ w, E w ∂t.π)) := by
      rw [integral_add (integrable_const (1/2:ℝ)) (hEi0.const_mul C),
        integral_const_mul,integral_add (integrable_const _) (hEI.const_mul _),integral_const_mul,
        integral_const,integral_const,probReal_univ,one_smul,one_smul]
    _ ≤ _ := by gcongr
end KineticRiesz.Impl.LaneH.SlowUltra
