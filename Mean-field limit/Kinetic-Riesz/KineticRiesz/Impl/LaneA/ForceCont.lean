module

public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# A: time continuity of the Vlasov force of the weighted class

`weightedCharSol_force_continuousOn`: for a member of the weighted characteristic class, the force
`u ↦ vlasovForce K (f u) x` is continuous on `[0,T]` for every `x`.

Route (Vitali): `F_u(x) = ∫ K(x - X_u z) dμ(z)` with `μ = f 0 dz` finite (pushforward clause);
pointwise convergence `μ`-a.e. (the exceptional set `{X_{u₀} z = x}` is `μ`-null, its image lying in
the Lebesgue-null slice `{p.1 = x}`); uniform integrability from a `u`-uniform `L^q` bound, `q > 1`,
obtained from `kernel_weight_bound_gen` applied to `|K|^q`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- `a ≤ 1 + a^q` for `q ≥ 1`. -/
theorem enorm_le_one_add_rpow {a : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) : a ≤ 1 + a ^ q := by
  by_cases ha : a ≤ 1
  · exact ha.trans le_self_add
  · push Not at ha
    calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
      _ ≤ a ^ q := ENNReal.rpow_le_rpow_of_exponent_le ha.le hq
      _ ≤ 1 + a ^ q := le_add_self

/-- A family bounded in `L^q`, `q > 1`, is uniformly integrable (in `L¹`). -/
theorem unifIntegrable_of_lintegral_rpow_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} {g : ι → α → E} {q : ℝ} (hq : 1 < q)
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hb₀ : ∀ i, ∫⁻ a, ‖g i a‖ₑ ^ q ∂μ ≤ M₀) : UnifIntegrable g 1 μ := by
  set M : ℝ≥0∞ := M₀ + 1 with hMdef
  have hM : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨hM₀, ENNReal.one_ne_top⟩
  have hM0 : M ≠ 0 := by simp [hMdef]
  have hb : ∀ i, ∫⁻ a, ‖g i a‖ₑ ^ q ∂μ ≤ M := fun i => (hb₀ i).trans le_self_add
  refine unifIntegrable_of le_rfl ENNReal.one_ne_top hg fun ε hε => ?_
  set ε' : ℝ≥0∞ := min ε 1 with hε'
  have hε'0 : ε' ≠ 0 := (lt_min hε zero_lt_one).ne'
  have hε'top : ε' ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hMe : M / ε' ≠ ∞ := (ENNReal.div_lt_top hM hε'0).ne
  set N : ℝ≥0 := (M / ε').toNNReal with hN
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq0 : (0 : ℝ) ≤ q - 1 := by linarith
  refine ⟨N ^ (q - 1)⁻¹, fun i => ?_⟩
  set C : ℝ≥0 := N ^ (q - 1)⁻¹ with hC
  have hCq : ((C : ℝ≥0∞)) ^ (q - 1) = M / ε' := by
    rw [← ENNReal.coe_rpow_of_nonneg C hq0, hC, NNReal.rpow_inv_rpow hq1, hN,
      ENNReal.coe_toNNReal hMe]
  have hmI : AEStronglyMeasurable ({x | C ≤ ‖g i x‖₊}.indicator (g i)) μ := by
    refine ⟨{x | C ≤ ‖(hg i).mk _ x‖₊}.indicator ((hg i).mk _),
      (hg i).stronglyMeasurable_mk.indicator
        (measurableSet_le measurable_const (hg i).stronglyMeasurable_mk.nnnorm.measurable), ?_⟩
    filter_upwards [(hg i).ae_eq_mk] with x hx
    simp only [Set.indicator, Set.mem_setOf_eq, hx]
  rw [eLpNorm_one_eq_lintegral_enorm hmI]
  have hpt : ∀ a, (C : ℝ≥0∞) ^ (q - 1) *
      ‖({x | C ≤ ‖g i x‖₊}.indicator (g i)) a‖ₑ ≤ ‖g i a‖ₑ ^ q := by
    intro a
    by_cases ha : a ∈ {x | C ≤ ‖g i x‖₊}
    · rw [indicator_of_mem ha]
      have hCa : (C : ℝ≥0∞) ≤ ‖g i a‖ₑ := by
        have : C ≤ ‖g i a‖₊ := ha
        rw [← ofReal_norm, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; exact_mod_cast this
      calc (C : ℝ≥0∞) ^ (q - 1) * ‖g i a‖ₑ ≤ ‖g i a‖ₑ ^ (q - 1) * ‖g i a‖ₑ ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
            exact mul_le_mul' (ENNReal.rpow_le_rpow hCa hq0) le_rfl
        _ = ‖g i a‖ₑ ^ q := by
            by_cases h0 : ‖g i a‖ₑ = 0
            · rw [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < q - 1), zero_mul,
                ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < q)]
            · rw [← ENNReal.rpow_add _ _ h0 enorm_ne_top]; ring_nf
    · rw [indicator_of_notMem ha, enorm_zero, mul_zero]; exact bot_le
  have hint : (C : ℝ≥0∞) ^ (q - 1) *
      ∫⁻ a, ‖({x | C ≤ ‖g i x‖₊}.indicator (g i)) a‖ₑ ∂μ ≤ M := by
    rw [← lintegral_const_mul' _ _ (by rw [hCq]; exact hMe)]
    exact (lintegral_mono hpt).trans (hb i)
  rw [hCq] at hint
  have hpos : M / ε' ≠ 0 := (ENNReal.div_pos hM0 hε'top).ne'
  have h2 := (ENNReal.mul_le_iff_le_inv hpos hMe).1 hint
  rw [ENNReal.inv_div (Or.inl hε'top) (Or.inl hε'0), ENNReal.div_mul_cancel hM0 hM] at h2
  exact h2.trans (min_le_left _ _)

/-- `|K|^q` with some `q > 1` against the sheared weight, uniformly (via `kernel_weight_bound_gen`). -/
theorem kernel_rpow_weight_bound {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ q : ℝ, 1 < q ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (a : ℝ) (x : Pos d),
      ∫⁻ z : Phase d, ‖K (x - z.1)‖ₑ ^ q * ENNReal.ofReal (w (z.1 - a • z.2, z.2)) ≤ B := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set α : ℝ := max (1 + s) 1 with hαdef
  have hα1 : 1 ≤ α := le_max_right _ _
  have hαd : α < d := max_lt (by linarith) (by linarith)
  have hα0 : 0 < α := by linarith
  set q : ℝ := (1 + d / α) / 2 with hqdef
  have hdα : 1 < d / α := (one_lt_div hα0).2 hαd
  have hq1 : 1 < q := by rw [hqdef]; linarith
  have hq0 : 0 ≤ q := by linarith
  have hαq : α * q < d := by
    rw [hqdef, mul_div_assoc', mul_add, mul_one, mul_div_cancel₀ _ hα0.ne']; linarith
  refine ⟨q, hq1, ?_⟩
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  set e0 : Pos d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) with he0def
  have he0 : ‖e0‖ = 1 := by simp [he0def]
  set Kq : Pos d → Pos d := fun y => (‖K (-y)‖ ^ q) • e0 with hKqdef
  have hKqn : ∀ y, ‖Kq y‖ = ‖K (-y)‖ ^ q := fun y => by
    rw [hKqdef, norm_smul, he0, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hKqe : ∀ y, ‖Kq y‖ₑ = ‖K (-y)‖ₑ ^ q := fun y => by
    rw [← ofReal_norm, hKqn, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0, ofReal_norm]
  have hKqm : Measurable Kq :=
    (((hKm.comp measurable_neg).norm).pow_const q).smul_const e0
  have hCK : 0 ≤ CK := by
    have := (hKb 0 (by norm_num)).2 e0 (by rw [he0])
    exact (norm_nonneg _).trans this
  have hint : IntegrableOn Kq (Metric.ball (0 : Pos d) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := CK ^ q) (α := α * q) (by rw [hfin]; omega)
      (by rw [hfin]; exact hαq) ?_ hKqm.aestronglyMeasurable
    have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball]
      with y hy0 hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h0 := (hKb 0 (by norm_num)).1 (-y) (by rwa [norm_neg]) (by rw [norm_neg]; exact hy.le)
    rw [norm_iteratedFDeriv_zero, norm_neg] at h0
    have h1 : ‖K (-y)‖ ≤ CK * ‖y‖ ^ (-α) := by
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ hCK)
      exact Real.rpow_le_rpow_of_exponent_ge hny hy.le (by push_cast; linarith [le_max_left (1 + s) 1])
    rw [hKqn]
    calc ‖K (-y)‖ ^ q ≤ (CK * ‖y‖ ^ (-α)) ^ q := Real.rpow_le_rpow (norm_nonneg _) h1 hq0
      _ = CK ^ q * ‖y‖ ^ (-(α * q)) := by
          rw [Real.mul_rpow hCK (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul
            (norm_nonneg _)]
          ring_nf
  have hfar : ∀ y : Pos d, 1 ≤ ‖y‖ → ‖Kq y‖ ≤ CK ^ q := fun y hy => by
    have h0 := (hKb 0 (by norm_num)).2 (-y) (by rwa [norm_neg])
    rw [norm_iteratedFDeriv_zero] at h0
    rw [hKqn]; exact Real.rpow_le_rpow (norm_nonneg _) h0 hq0
  obtain ⟨B, hB, hbd⟩ := kernel_weight_bound_gen hd hKqm hint.2 hfar hw
  refine ⟨B, hB, fun a x => ?_⟩
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hbd a x)
  rw [hKqe, neg_sub]

/-- A:force continuity in time for the weighted class (consumer: C, lem_pair d=2 pair path). -/
theorem weightedCharSol_force_continuousOn {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsWeightedCharSol K w f₀ T f Φ) :
    ∀ x, ContinuousOn (fun u => vlasovForce K (f u) x) (Icc (0 : ℝ) T) := by
  intro x
  by_cases hT : 0 ≤ T
  swap
  · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  obtain ⟨q, hq1, Bq, hBq, hbdq⟩ := kernel_rpow_weight_bound hd hK2 hKb hsd hw
  obtain ⟨C, hC⟩ := h.weighted
  have hwpos := hw.1
  have hC0 : 0 ≤ C := by
    have h1 := (hC 0 h0).1 0
    have h2 := h.nonneg 0 h0 0
    have h3 : 0 < shearWeight w 0 0 := hwpos _
    by_contra hneg; push Not at hneg; nlinarith
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have cont : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f t) := fun t ht => (h.regular t ht).1.continuous
  set μ : Measure (Phase d) := volume.withDensity (fun z => ENNReal.ofReal (f 0 z)) with hμ
  have hp0 : volume.withDensity (fun z => ENNReal.ofReal (f₀ z)) = μ := by
    have p := h.pushforward 0 h0
    rwa [show Φ 0 = id from funext h.flow_zero, Measure.map_id] at p
  have hpt : ∀ t ∈ Icc (0 : ℝ) T, μ.map (Φ t) =
      volume.withDensity (fun z => ENNReal.ofReal (f t z)) := fun t ht => by
    rw [← hp0]; exact h.pushforward t ht
  have wint : Integrable w := by
    obtain ⟨hpos, hC2, -, hint⟩ := hw
    refine hint.mono' hC2.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    nlinarith [hpos z, sq_nonneg ‖z.2‖]
  have hf0int : Integrable (f 0) := by
    refine (wint.const_mul C).mono' (cont 0 h0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (h.nonneg 0 h0 z)]
    have := (hC 0 h0).1 z
    simpa [shearWeight] using this
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf0int.2
  -- flow extended constantly outside `[0,T]`
  set Ψ : ℝ → Phase d → Phase d := fun u z => Φ (projIcc 0 T hT u) z with hΨ
  have hΨc : ∀ z, Continuous fun u => Ψ u z := fun z =>
    (show ContinuousOn (fun u => Φ u z) (Icc 0 T) from fun u hu =>
      (h.flow_ode z u hu).continuousWithinAt).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) (fun u => (projIcc 0 T hT u).2)
  have hΨm : ∀ u, Measurable (Ψ u) := fun u =>
    (h.flow_continuous _ (projIcc 0 T hT u).2).measurable
  set G : ℝ → Pos d := fun u => ∫ z, K (x - (Ψ u z).1) ∂μ with hG
  have hGF : ∀ u ∈ Icc (0 : ℝ) T, vlasovForce K (f u) x = G u := by
    intro u hu
    have hm0 : Measurable fun z => ENNReal.ofReal (f 0 z) :=
      (cont 0 h0).measurable.ennreal_ofReal
    rw [weightedCharSol_force_rep hKm h u hu x]
    show _ = ∫ z, K (x - (Ψ u z).1) ∂(volume.withDensity fun z => ENNReal.ofReal (f 0 z))
    rw [integral_withDensity_eq_integral_toReal_smul hm0
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hΨ, projIcc_of_mem hT hu]
    congr 1; funext z
    rw [ENNReal.toReal_ofReal (h.nonneg 0 h0 z)]
  -- uniform `L^q` bound
  have hmeasI : Measurable fun p : Phase d => ‖K (x - p.1)‖ₑ ^ q :=
    ((hKm.comp (measurable_const.sub measurable_fst)).enorm).pow_const q
  set M : ℝ≥0∞ := ENNReal.ofReal C * Bq with hM
  have hMtop : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBq
  have hLqt : ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, ‖K (x - (Φ t z).1)‖ₑ ^ q ∂μ ≤ M := by
    intro t ht
    have e1 : ∫⁻ z, ‖K (x - (Φ t z).1)‖ₑ ^ q ∂μ =
        ∫⁻ p, ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q := by
      rw [← lintegral_map hmeasI (h.flow_continuous t ht).measurable, hpt t ht]
      exact lintegral_withDensity_eq_lintegral_mul _
        (cont t ht).measurable.ennreal_ofReal hmeasI
    have e2 : ∀ p : Phase d, ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q ≤
        ENNReal.ofReal C * (‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - t • p.2, p.2))) := by
      intro p
      have h1 : ENNReal.ofReal (f t p) ≤
          ENNReal.ofReal C * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) := by
        rw [← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal ((hC t ht).1 p)
      calc ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q
          ≤ ENNReal.ofReal C * ENNReal.ofReal (w (p.1 - t • p.2, p.2)) *
              ‖K (x - p.1)‖ₑ ^ q := mul_le_mul' h1 le_rfl
        _ = ENNReal.ofReal C * (‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - t • p.2, p.2))) := by
          rw [mul_assoc, mul_comm (ENNReal.ofReal (w (p.1 - t • p.2, p.2)))]
    rw [e1]
    refine (lintegral_mono e2).trans ?_
    rw [lintegral_const_mul' (ENNReal.ofReal C)
      (fun p : Phase d => ‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - t • p.2, p.2)))
      ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hbdq t x)
  have hLq : ∀ u, ∫⁻ z, ‖K (x - (Ψ u z).1)‖ₑ ^ q ∂μ ≤ M := fun u =>
    hLqt _ (projIcc 0 T hT u).2
  have hgm : ∀ u, AEStronglyMeasurable (fun z => K (x - (Ψ u z).1)) μ := fun u =>
    (hKm.comp (measurable_const.sub (measurable_fst.comp (hΨm u)))).aestronglyMeasurable
  have hgint : ∀ u, Integrable (fun z => K (x - (Ψ u z).1)) μ := by
    intro u
    refine ⟨hgm u, ?_⟩
    have hle : ∫⁻ z, ‖K (x - (Ψ u z).1)‖ₑ ∂μ ≤ ∫⁻ z, (1 + ‖K (x - (Ψ u z).1)‖ₑ ^ q) ∂μ :=
      lintegral_mono fun z => enorm_le_one_add_rpow hq1.le
    rw [lintegral_add_left measurable_const, lintegral_one] at hle
    exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
      (hLq u).trans_lt hMtop.lt_top⟩)
  -- the exceptional set is null
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hnull : ∀ t ∈ Icc (0 : ℝ) T, μ {z | (Φ t z).1 = x} = 0 := by
    intro t ht
    have hA : MeasurableSet {p : Phase d | p.1 = x} :=
      measurable_fst (measurableSet_singleton x)
    rw [show {z | (Φ t z).1 = x} = Φ t ⁻¹' {p : Phase d | p.1 = x} from rfl,
      ← Measure.map_apply (h.flow_continuous t ht).measurable hA, hpt t ht]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [show {p : Phase d | p.1 = x} = ({x} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) by
      ext p; simp, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  -- continuity of `G` by Vitali
  have hGc : Continuous G := by
    rw [continuous_iff_seqContinuous]
    intro useq u0 hu
    have hae : ∀ᵐ z ∂μ, Tendsto (fun n => K (x - (Ψ (useq n) z).1)) atTop
        (𝓝 (K (x - (Ψ u0 z).1))) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (hnull _ (projIcc 0 T hT u0).2)] with z hz
      have hne : x - (Ψ u0 z).1 ≠ 0 := by
        intro h0'; exact hz (sub_eq_zero.1 h0').symm
      have hKc : ContinuousAt K (x - (Ψ u0 z).1) :=
        hK2.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hne)
      have htend : Tendsto (fun n => x - (Ψ (useq n) z).1) atTop (𝓝 (x - (Ψ u0 z).1)) :=
        tendsto_const_nhds.sub ((continuous_fst.tendsto _).comp (((hΨc z).tendsto u0).comp hu))
      exact hKc.tendsto.comp htend
    have hui := unifIntegrable_of_lintegral_rpow_le hq1 (fun n => hgm (useq n)) hMtop
      (fun n => hLq (useq n))
    have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => hgm (useq n)) (memLp_one_iff_integrable.2 (hgint u0)) hui hae
    exact tendsto_integral_of_L1' _ (Filter.Eventually.of_forall fun n => hgint _) hL1
  exact hGc.continuousOn.congr fun u hu => hGF u hu

end KineticRiesz.LaneA
