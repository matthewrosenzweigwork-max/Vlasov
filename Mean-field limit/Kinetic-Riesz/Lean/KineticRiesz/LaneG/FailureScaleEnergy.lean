module

public import KineticRiesz.LaneG.FailureScaleDyn
public import KineticRiesz.LaneG.FailureEnergy

/-!
# th:failure, node F17b-2: energies under eq:scale at `T = 1` (l.5817-5821)

`D = (x,v) ↦ (a x, a v)`, `λ a^{s+2} = 1`, `f' = D_♯ f = pushDens (phaseScale d a a) f`.
* `vlasovEnergy_pushDens`: `H(D_♯ f) = a² (K(f)/2 + λ I(f)/2) - 1_{s=0} (log a)/2`, with finiteness.
* `energy_scale_lintegral_le`: `E_{D_♯P} |H_N - H(f')| ≤ a² E_P |K_N - K(f)/2| + a²λ E_P |I_N - I(f)/2|
  + |log a| |(N-1)/(2N) - 1/2|`, where `K_N`, `I_N` are the kinetic and interaction parts of I5-E.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

theorem measurable_pushDens {f : Phase d → ℝ} (hfm : Measurable f) (L : Phase d ≃L[ℝ] Phase d) :
    Measurable (pushDens L f) :=
  measurable_const.mul (hfm.comp L.symm.continuous.measurable)

theorem densMeas_pushDens {f : Phase d → ℝ} (hfm : Measurable f) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    densMeas (pushDens (phaseScale d ha hb) f) = (densMeas f).map (phaseScale d ha hb) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact densLaw_pushDens (phaseScale d ha hb) hfm

theorem isProbabilityMeasure_densMeas {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (densMeas f) := by
  refine ⟨?_⟩
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Eventually.of_forall hf.1), hf.2.2,
    ENNReal.ofReal_one]

theorem kineticPart_eq_lintegral {f : Phase d → ℝ} (hfm : Measurable f) :
    kineticPart f = ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) := by
  unfold kineticPart densMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
    (show Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2) from
      (continuous_snd.norm.pow 2).measurable.ennreal_ofReal)]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  exact (ENNReal.ofReal_mul (sq_nonneg _)).trans (mul_comm _ _)

theorem kineticPart_pushDens {f : Phase d → ℝ} (hfm : Measurable f) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    kineticPart (pushDens (phaseScale d ha hb) f) = ENNReal.ofReal (b ^ 2) * kineticPart f := by
  have hm : Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2) :=
    (continuous_snd.norm.pow 2).measurable.ennreal_ofReal
  rw [kineticPart_eq_lintegral (measurable_pushDens hfm _), densMeas_pushDens hfm ha hb,
    lintegral_map hm (phaseScale d ha hb).continuous.measurable, kineticPart_eq_lintegral hfm,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun z => ?_
  rw [phaseScale_apply, ← ENNReal.ofReal_mul (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]

theorem measurable_rieszPotential_diff (s : ℝ) :
    Measurable fun p : Phase d × Phase d => rieszPotential s (p.1.1 - p.2.1) :=
  (restore_measurable_rieszPotential (d := d) s).comp (by fun_prop)

theorem interaction_eq_lintegral {f : Phase d → ℝ} (hfm : Measurable f) (s : ℝ) :
    interactionPos s f = ∫⁻ p : Phase d × Phase d,
        ENNReal.ofReal (rieszPotential s (p.1.1 - p.2.1)) ∂((densMeas f).prod (densMeas f)) ∧
      interactionNeg s f = ∫⁻ p : Phase d × Phase d,
        ENNReal.ofReal (-rieszPotential s (p.1.1 - p.2.1)) ∂((densMeas f).prod (densMeas f)) := by
  have hg := restore_measurable_rieszPotential (d := d) s
  constructor
  · rw [lintegral_pair_densMeas hfm (G := fun q : Pos d × Pos d =>
      ENNReal.ofReal (rieszPotential s (q.1 - q.2))) (hg.comp (by fun_prop)).ennreal_ofReal]
    rfl
  · rw [lintegral_pair_densMeas hfm (G := fun q : Pos d × Pos d =>
      ENNReal.ofReal (-rieszPotential s (q.1 - q.2))) (hg.comp (by fun_prop)).neg.ennreal_ofReal]
    rfl

theorem lintegral_pair_pushDens {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {a : ℝ} (ha : a ≠ 0) {G : Pos d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p : Phase d × Phase d, G (p.1.1 - p.2.1)
        ∂((densMeas (pushDens (phaseScale d ha ha) f)).prod
          (densMeas (pushDens (phaseScale d ha ha) f))) =
      ∫⁻ p : Phase d × Phase d, G (a • (p.1.1 - p.2.1)) ∂((densMeas f).prod (densMeas f)) := by
  have := isProbabilityMeasure_densMeas hf
  have hL := (phaseScale d ha ha).continuous.measurable
  rw [densMeas_pushDens hfm ha ha, Measure.map_prod_map _ _ hL hL,
    lintegral_map (f := fun p : Phase d × Phase d => G (p.1.1 - p.2.1)) (hG.comp (by fun_prop))
      (hL.prodMap hL)]
  refine lintegral_congr fun p => ?_
  simp only [Prod.map, phaseScale_apply, smul_sub]

theorem integrable_of_lintegral_pos_neg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {H : α → ℝ} (hHm : AEStronglyMeasurable H ν) (h1 : ∫⁻ x, ENNReal.ofReal (H x) ∂ν ≠ ⊤)
    (h2 : ∫⁻ x, ENNReal.ofReal (-H x) ∂ν ≠ ⊤) : Integrable H ν := by
  refine ⟨hHm, ?_⟩
  show ∫⁻ x, ‖H x‖ₑ ∂ν < ⊤
  calc ∫⁻ x, ‖H x‖ₑ ∂ν ≤ ∫⁻ x, (ENNReal.ofReal (H x) + ENNReal.ofReal (-H x)) ∂ν := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        rcases le_total 0 (H x) with h | h
        · rw [abs_of_nonneg h]; exact le_self_add
        · rw [abs_of_nonpos h]; exact le_add_self
    _ = ∫⁻ x, ENNReal.ofReal (H x) ∂ν + ∫⁻ x, ENNReal.ofReal (-H x) ∂ν :=
        lintegral_add_left' hHm.aemeasurable.ennreal_ofReal _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩

theorem ae_ne_diag (hd : 1 ≤ d) {f : Phase d → ℝ} :
    ∀ᵐ p ∂((densMeas f).prod (densMeas f)), p.1.1 - p.2.1 ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : MeasurableSet {p : Phase d × Phase d | p.1.1 - p.2.1 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have : SFinite (densMeas f) := by unfold densMeas; infer_instance
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.measure_prod_null hs]
  refine Eventually.of_forall fun z => ?_
  have hsub : Prod.mk z ⁻¹' {p : Phase d × Phase d | p.1.1 - p.2.1 = 0} =
      ({z.1} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) := by
    ext w; simp [sub_eq_zero, eq_comm]
  show densMeas f (Prod.mk z ⁻¹' {p : Phase d × Phase d | p.1.1 - p.2.1 = 0}) = 0
  rw [hsub]
  unfold densMeas
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- eq:scale for the Vlasov energy (l.5820), `T = 1`. -/
theorem vlasovEnergy_pushDens {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f) (hfin : VlasovEnergyFinite s f)
    {lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1) :
    VlasovEnergyFinite s (pushDens (phaseScale d ha.ne' ha.ne') f) ∧
      vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') f) =
        a ^ 2 * ((kineticPart f).toReal / 2 +
          lam * (((interactionPos s f).toReal - (interactionNeg s f).toReal) / 2)) -
        (if s = 0 then Real.log a / 2 else 0) := by
  have hP := isProbabilityMeasure_densMeas hf
  have hgm := restore_measurable_rieszPotential (d := d) s
  have hk := kineticPart_pushDens hfm ha.ne' ha.ne'
  obtain ⟨hIp, hIn⟩ := interaction_eq_lintegral hfm s
  obtain ⟨hIp', hIn'⟩ := interaction_eq_lintegral (measurable_pushDens hfm (phaseScale d ha.ne' ha.ne')) s
  rw [lintegral_pair_pushDens hf hfm ha.ne' (G := fun y => ENNReal.ofReal (rieszPotential s y))
    hgm.ennreal_ofReal] at hIp'
  rw [lintegral_pair_pushDens hf hfm ha.ne' (G := fun y => ENNReal.ofReal (-rieszPotential s y))
    hgm.neg.ennreal_ofReal] at hIn'
  have hkfin : kineticPart (pushDens (phaseScale d ha.ne' ha.ne') f) < ⊤ := by
    rw [hk]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.1
  have hkr : (kineticPart (pushDens (phaseScale d ha.ne' ha.ne') f)).toReal =
      a ^ 2 * (kineticPart f).toReal := by
    rw [hk, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  rcases hs with ⟨hs0, _⟩ | ⟨hs0, hd2⟩
  · -- `s > 0`: both parts scale by `λ a²`
    have hpt : ∀ y : Pos d, rieszPotential s (a • y) = lam * a ^ 2 * rieszPotential s y := by
      intro y
      have := rieszPotential_smul ha hrel y (fun h => absurd h hs0.ne')
      simpa [hs0.ne'] using this
    have hlam : 0 ≤ lam * a ^ 2 := by
      by_contra h
      have hpow : 0 < a ^ (s + 2) := Real.rpow_pos_of_pos ha _
      have : lam < 0 := by
        by_contra h'; exact h (mul_nonneg (not_lt.1 h') (sq_nonneg _))
      have : lam * 1 ^ 2 * a ^ (s + 2) < 0 := by
        rw [one_pow, mul_one]; exact mul_neg_of_neg_of_pos this hpow
      linarith
    have hP' : interactionPos s (pushDens (phaseScale d ha.ne' ha.ne') f) =
        ENNReal.ofReal (lam * a ^ 2) * interactionPos s f := by
      rw [hIp', hIp, ← lintegral_const_mul _ ((measurable_rieszPotential_diff s).ennreal_ofReal)]
      refine lintegral_congr fun p => ?_
      rw [hpt, ENNReal.ofReal_mul hlam]
    have hN' : interactionNeg s (pushDens (phaseScale d ha.ne' ha.ne') f) =
        ENNReal.ofReal (lam * a ^ 2) * interactionNeg s f := by
      rw [hIn', hIn, ← lintegral_const_mul _ (show Measurable fun p : Phase d × Phase d =>
        ENNReal.ofReal (-rieszPotential s (p.1.1 - p.2.1)) from
          (measurable_rieszPotential_diff s).neg.ennreal_ofReal)]
      refine lintegral_congr fun p => ?_
      rw [hpt, ← ENNReal.ofReal_mul hlam, mul_neg]
    refine ⟨⟨hkfin, ?_, ?_⟩, ?_⟩
    · rw [hP']; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.2.1
    · rw [hN']; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.2.2
    · rw [vlasovEnergy, hkr, hP', hN', ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlam, show (if s = 0 then Real.log a / 2 else 0) = 0 by simp [hs0.ne']]
      ring
  · -- `s = 0`: real integrals, `g(a y) = g(y) - log a` off the null diagonal
    subst hs0
    have hl : lam * a ^ 2 = 1 := by
      have h := hrel
      rw [zero_add, Real.rpow_two, one_pow, mul_one] at h
      exact h
    have hpt : ∀ y : Pos d, y ≠ 0 → rieszPotential 0 (a • y) = rieszPotential 0 y - Real.log a := by
      intro y hy
      have := rieszPotential_smul ha hrel y (fun _ => hy)
      rw [mul_one, hl, one_mul] at this
      simpa using this
    set ν := (densMeas f).prod (densMeas f) with hν
    set G : Phase d × Phase d → ℝ := fun p => rieszPotential 0 (p.1.1 - p.2.1) with hG
    have hGm : Measurable G := measurable_rieszPotential_diff 0
    have hGi : Integrable G ν := integrable_of_lintegral_pos_neg hGm.aestronglyMeasurable
      (by rw [← hIp]; exact hfin.2.1.ne) (by rw [← hIn]; exact hfin.2.2.ne)
    have hGi' : Integrable (fun p => G p - Real.log a) ν := hGi.sub (integrable_const _)
    have hae : ∀ᵐ p ∂ν, rieszPotential 0 (a • (p.1.1 - p.2.1)) = G p - Real.log a :=
      (ae_ne_diag (by omega)).mono fun p hp => hpt _ hp
    have hP' : interactionPos 0 (pushDens (phaseScale d ha.ne' ha.ne') f) =
        ∫⁻ p, ENNReal.ofReal (G p - Real.log a) ∂ν := by
      rw [hIp']; exact lintegral_congr_ae (hae.mono fun p hp => congrArg ENNReal.ofReal hp)
    have hN' : interactionNeg 0 (pushDens (phaseScale d ha.ne' ha.ne') f) =
        ∫⁻ p, ENNReal.ofReal (-(G p - Real.log a)) ∂ν := by
      rw [hIn']
      exact lintegral_congr_ae (hae.mono fun p hp => congrArg (fun x => ENNReal.ofReal (-x)) hp)
    have hd1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGi
    have hd2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGi'
    have hν1 : ν univ = 1 := by
      rw [hν, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    have hint : ∫ p, (G p - Real.log a) ∂ν = ∫ p, G p ∂ν - Real.log a := by
      rw [integral_sub hGi (integrable_const _), integral_const, smul_eq_mul, measureReal_def, hν1,
        ENNReal.toReal_one, one_mul]
    refine ⟨⟨hkfin, ?_, ?_⟩, ?_⟩
    · rw [hP']; exact hGi'.lintegral_lt_top
    · rw [hN']; exact hGi'.neg.lintegral_lt_top
    · rw [vlasovEnergy, hkr, hP', hN', ← hd2, hint, hd1, hIp, hIn,
        show (if (0 : ℝ) = 0 then Real.log a / 2 else 0) = Real.log a / 2 by simp]
      linear_combination (-((∫⁻ p, ENNReal.ofReal (G p) ∂ν).toReal / 2 -
        (∫⁻ p, ENNReal.ofReal (-G p) ∂ν).toReal / 2)) * hl

/-- eq:scale for the mean energy error (l.5819-5821), `T = 1`: the error of `D_♯P` is controlled by
the kinetic and interaction errors of `P` (the quantities of I5-E) and the `s = 0` log shift. -/
theorem energy_scale_lintegral_le {s lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {N : ℕ} (P : Measure (Config d N)) (hnc : ∀ᵐ Z ∂P, s = 0 → NoCollision Z) (k i : ℝ) :
    ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z -
        (a ^ 2 * (k / 2 + lam * (i / 2)) - (if s = 0 then Real.log a / 2 else 0))|
        ∂(P.map (scaleMap a a)) ≤
      ENNReal.ofReal (a ^ 2) *
          ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ j, ‖(Z j).2‖ ^ 2 - k / 2| ∂P +
        (ENNReal.ofReal (a ^ 2 * |lam|) *
          ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) - i / 2| ∂P +
          ENNReal.ofReal (|Real.log a| * |((N : ℝ) - 1) / (2 * N) - 1 / 2|) * P univ) := by
  let De : Config d N ≃ᵐ Config d N := (configScale d N ha.ne' ha.ne').toHomeomorph.toMeasurableEquiv
  have hDe : (De : Config d N → Config d N) = scaleMap a a := rfl
  have hemb : MeasurableEmbedding (scaleMap (d := d) (N := N) a a) := by
    rw [← hDe]; exact De.measurableEmbedding
  rw [hemb.lintegral_map]
  set K : Config d N → ℝ := fun Z => (2 * (N : ℝ))⁻¹ * ∑ j, ‖(Z j).2‖ ^ 2 with hK
  set I : Config d N → ℝ := fun Z => ((N : ℝ) ^ 2)⁻¹ *
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1) with hI
  set c : ℝ := |Real.log a| * |((N : ℝ) - 1) / (2 * N) - 1 / 2| with hc
  have hKm : Measurable fun Z => ENNReal.ofReal (a ^ 2) * ENNReal.ofReal |K Z - k / 2| := by
    refine measurable_const.mul (Measurable.ennreal_ofReal ?_)
    exact (show Continuous fun Z : Config d N => |K Z - k / 2| by simp only [hK]; fun_prop).measurable
  calc ∫⁻ Z, ENNReal.ofReal |particleEnergy s (scaleMap a a Z) -
          (a ^ 2 * (k / 2 + lam * (i / 2)) - (if s = 0 then Real.log a / 2 else 0))| ∂P
      ≤ ∫⁻ Z, (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal |K Z - k / 2| +
          (ENNReal.ofReal (a ^ 2 * |lam|) * ENNReal.ofReal |I Z - i / 2| + ENNReal.ofReal c)) ∂P := by
        refine lintegral_mono_ae (hnc.mono fun Z hZ => ?_)
        have hE := particleEnergy_scale (T := 1) ha hrel Z hZ
        rw [mul_one] at hE
        rw [hE, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog : |(if s = 0 then ((N : ℝ) - 1) / (2 * N) * Real.log a else 0) -
            (if s = 0 then Real.log a / 2 else 0)| ≤ c := by
          split_ifs
          · rw [hc, ← abs_mul]; exact le_of_eq (by ring_nf)
          · rw [sub_zero, abs_zero]; positivity
        have heq : a ^ 2 * (K Z + lam * I Z) -
            (if s = 0 then ((N : ℝ) - 1) / (2 * N) * Real.log a else 0) -
            (a ^ 2 * (k / 2 + lam * (i / 2)) - (if s = 0 then Real.log a / 2 else 0)) =
            a ^ 2 * (K Z - k / 2) + (a ^ 2 * lam * (I Z - i / 2) -
              ((if s = 0 then ((N : ℝ) - 1) / (2 * N) * Real.log a else 0) -
                (if s = 0 then Real.log a / 2 else 0))) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ((abs_sub _ _).trans
          (add_le_add (le_of_eq ?_) hlog)))
        · rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
        · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
    _ = _ := by
        rw [lintegral_add_left' hKm.aemeasurable, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]

end KineticRiesz.Impl.LaneG.Failure
