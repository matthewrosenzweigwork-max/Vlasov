module
public import KineticRiesz.Pro.PrManyBumpGeometry
public import KineticRiesz.Pro.PrManyMassLimit

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal
variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

/-- The actual physical energy bad-event bound at one number of representative
grids. The deterministic own-grid error enters only in the chosen window.
The bound applies uniformly in every realized gauge noise. -/
theorem trimmed_energy_event (v : ProcedureRow hq μ θ N side)
    (hb : BumpWith q hq c h μ) (ha : 0 < massKept μ (trimScale n))
    {M p ε B C : ℝ} (hM : 0 < M) (hp : 1 ≤ p) (hε : 0 < ε) (hB : 0 ≤ B)
    (hμ : IsProbDensity μ) (hfin : VlasovEnergyFinite s μ)
    (hkin : ∀ᵐ z ∂densMeas μ, (1/2:ℝ)*‖z.2‖^2 ≤ M)
    (hmom : (∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
      ∂((densMeas μ).prod (densMeas μ))) ≠ ⊤)
    (hC : 0 ≤ C)
    (hbound : (∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
      ∂((densMeas μ).prod (densMeas μ))) ≤ ENNReal.ofReal C)
    (hbias : 2*M*(1-massKept μ (trimScale n)) + M*(1-(massKept μ (trimScale n))^2) +
        (M/2)*(∑ i, gridWeight N side i^2) + M^(1-p)*C/2 ≤ ε)
    (hwindow : (3*ε+B/2)*v.scale ≤ 1)
    (hphys : ∀ U : Config d N, v.f U ≠ 0 →
      ∀ᵐ Z ∂prodLaw (trimmed μ (trimScale n)) n,
        (∀ i (a : GridIdx (side i)),
          |(1/2:ℝ)*‖(vertexOf (hq := hq) v.e U i a (Z i)).2‖^2| ≤ M) ∧
        ((N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i),
          |rieszPotential s ((vertexOf (hq := hq) v.e U i a (Z i)).1-
            (vertexOf (hq := hq) v.e U i b (Z i)).1)|) ≤ B)) :
    let P := prodLaw (trimmed μ (trimScale n)) n
    let G := fun U : Config d n × Config d N => labelled hq v.e (latent v.e U)
    (P.prod (configMeas v.f)) {U | 1 < |(particleEnergy s (G U)-vlasovEnergy s μ)*v.scale|} ≤
      ENNReal.ofReal ((64*M^2 * ∑ i, gridWeight N side i^2)/ε^2) +
        ((ENNReal.ofReal (massKept μ (trimScale n))^2)⁻¹ * ENNReal.ofReal (M^(1-p)) *
          ENNReal.ofReal C)/(2*ENNReal.ofReal ε) := by
  dsimp only
  let u := trimScale n
  let P := prodLaw (trimmed μ u) n
  let ν := configMeas v.f
  let F := labelled hq v.e ∘ latent v.e
  let E := vlasovEnergy s μ
  let K := ∑ i, gridWeight N side i^2
  let Cμ := ∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
    ∂((densMeas μ).prod (densMeas μ))
  have hν : IsProbabilityMeasure ν := v.noise.2.2.2.1
  have hn0 : 0 < n := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < u := by
    unfold u trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have ht : 0 < jitScale n θ := by unfold jitScale; positivity
  have hPt : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (trimmed_spec hb hu ha).1
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hFm := (labelled_measurable hq v.e).comp (latent_meas v.e)
  have hEm := KineticRiesz.Impl.LaneG.Failure.measurable_particleEnergy (d := d) (N := N) s
  have hBm : MeasurableSet {U : Config d n × Config d N |
      1 < |(particleEnergy s (labelled hq v.e (latent v.e U))-vlasovEnergy s μ)*v.scale|} :=
    measurableSet_lt measurable_const ((((hEm.comp hFm).sub measurable_const).mul_const v.scale).abs)
  apply conditional_event_le P ν hBm
  filter_upwards [config_supported v.noise.1.continuous.measurable] with U hU
  let H := fun Z => particleEnergy s (F (Z,U))
  let Y := fun Z => baselineClipped (hq := hq) v.e U s M Z
  let m := ∫ Z, Y Z ∂P
  let R := fun Z => totalPairResidual (hq := hq) v.e U s M Z/2
  have hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2 :=
    fun j z => additive_margin v.e v.positiveSide v.noise v.margin ht U hU j z
  have hdist := actual_clipped_mean v.e U v.positiveSide v.positiveN hb hu ha hm s hM.le
  have hc := signed_reference_bias hμ (bump_contDiff hb (n := 0)).continuous.measurable
    hfin hM hp hkin hmom
  have hCb : Cμ.toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa [ENNReal.toReal_ofReal hC] using h1
  have hd : |m-E| ≤ ε := by
    refine (abs_sub_le _ _ E).trans ((add_le_add hdist (hc.trans ?_)).trans hbias)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCb (by positivity)) (by norm_num)
  have hR0 (Z) : 0 ≤ R Z := by unfold R totalPairResidual pairResidual; positivity
  have hRm : Measurable R := (totalPairResidual_measurable v.e U s M).div_const _
  have hh : ∀ᵐ Z ∂P, |H Z - Y Z| ≤ B/2+R Z := by
    filter_upwards [hphys U hU] with Z hp
    exact actual_energy_vs_clipped v.e U Z v.positiveN v.positiveSide hp.1 hp.2
  refine le_trans (measure_mono (show {Z | 1 < |(H Z-E)*v.scale|} ⊆
      {Z | 3*ε+B/2 < |H Z-E|} from fun Z hZ => ?_))
    ((physical_deviation_event P hRm hR0 hε (by positivity : 0 ≤ B/2) hh hd).trans ?_)
  · simp only [Set.mem_setOf_eq,abs_mul,abs_of_pos v.positiveScale] at hZ ⊢
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hwindow hZ) v.positiveScale.le
  · refine add_le_add (baselineClipped_tail v.e U s hM.le v.positiveSide
      (weight_sum_of_equiv v.e v.positiveN) (densMeas (trimmed μ u)) hε) ?_
    have hr := totalPairResidual_lintegral v.e U hb hu ha hm s hM hp
    have hR : (∫⁻ Z, ENNReal.ofReal (R Z) ∂P) =
        (2:ℝ≥0∞)⁻¹ * ∫⁻ Z, ENNReal.ofReal (totalPairResidual (hq := hq) v.e U s M Z) ∂P := by
      simp only [R,div_eq_mul_inv, mul_comm _ ((2:ℝ)⁻¹),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat]
      exact lintegral_const_mul _ (totalPairResidual_measurable v.e U s M).ennreal_ofReal
    rw [hR,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv,←mul_assoc]
    · refine mul_le_mul' ?_ le_rfl
      rw [mul_comm _ ((2:ℝ≥0∞)⁻¹)]
      exact mul_le_mul' le_rfl (hr.trans (mul_le_mul' le_rfl hbound))
    all_goals simp

end KineticRiesz.Pro.PrMany
