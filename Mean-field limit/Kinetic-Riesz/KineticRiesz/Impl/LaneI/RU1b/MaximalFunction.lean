module

-- PROVENANCE (RU-1b, lane I port, 2026-12-15, R5 takeover). Copied from:
--   reuse/vlasov-9ed5c2c @ 9ed5c2c63663d2ecb23a3ac8d83ffedcf55217da
--   Mean-field limit/Vlasov-Poisson/3D/TerminalFieldCoulomb/Banuelos/MaximalFunction.lean
--   source sha256 c42fb06b550e642d59bd91b8d6ea8a2de0868a5a9064ec4289f509ce2ac2a731 (188 lines). Source toolchain v4.34.1; re-elaborated on v4.35.0.
-- Changes (Lean text otherwise verbatim): (1) module header and narrow public imports replace 'import Mathlib';
--   (2) namespace TerminalFieldCoulomb.Banuelos renamed to KineticRiesz.Impl.LaneI.RU1b; (3) provenance comment rewritten.

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

@[expose] public section

/-!
# Hardy–Littlewood maximal function: weak `(1,1)` bound and Lebesgue differentiation
(analytic input to `b_cz_decomposition`, Bañuelos Thm 5.7 / Cor 5.8)

For an additive Haar measure `μ` on a finite-dimensional real normed space `E` and
`u : E → ℝ≥0∞`, `maxFn μ u x = sup_{r>0} μ(B̄(x,r))⁻¹ ∫_{B̄(x,r)} u dμ`.

* `maxFn_weak_one_one`: `μ{α < maxFn u} ≤ 4^n α⁻¹ ∫ u` (`n = finrank E ≥ 1`), by Vitali covering
  (`τ = 4 > 3`), for every `u` with `∫ u < ∞` (no measurability assumption, outer measure);
* `isOpen_lt_maxFn`: `{α < maxFn u}` is open (so a Whitney decomposition applies);
* `ae_enorm_le_of_maxFn_le`: for `f ∈ L¹`, a.e. on `{maxFn ‖f‖ₑ ≤ α}` one has `‖f‖ₑ ≤ α`
  (Lebesgue differentiation).
-/

namespace KineticRiesz.Impl.LaneI.RU1b
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Hardy–Littlewood maximal function (closed balls) of `u : E → ℝ≥0∞`. -/
noncomputable def maxFn (u : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ r ∈ Ioi (0:ℝ), (μ (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, u y ∂μ

variable {μ}

theorem lt_maxFn_iff {u : E → ℝ≥0∞} {x : E} {α : ℝ≥0∞} :
    α < maxFn μ u x ↔ ∃ r > (0:ℝ), α < (μ (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, u y ∂μ := by
  simp only [maxFn, lt_iSup_iff, mem_Ioi, exists_prop]

theorem maxFn_weak_one_one (hn : 0 < Module.finrank ℝ E) {u : E → ℝ≥0∞}
    (hI : ∫⁻ y, u y ∂μ ≠ ∞) {α : ℝ≥0∞} (hα : 0 < α) (hα' : α ≠ ∞) :
    μ {x | α < maxFn μ u x} ≤ 4 ^ Module.finrank ℝ E * α⁻¹ * ∫⁻ y, u y ∂μ := by
  set n := Module.finrank ℝ E with hn_def
  set I := ∫⁻ y, u y ∂μ with hI_def
  set c := μ (ball (0:E) 1) with hc
  have hc0 : c ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hc1 : c ≠ ∞ := measure_ball_lt_top.ne
  have hball : ∀ (x : E) (r : ℝ), 0 ≤ r → μ (closedBall x r) = ENNReal.ofReal (r ^ n) * c :=
    fun x r hr => Measure.addHaar_closedBall μ x hr
  have hex : ∀ x ∈ {x | α < maxFn μ u x}, ∃ r : ℝ, 0 < r ∧
      α * μ (closedBall x r) < ∫⁻ y in closedBall x r, u y ∂μ := by
    intro x hx
    obtain ⟨r, hr, h⟩ := lt_maxFn_iff.1 hx
    refine ⟨r, hr, ?_⟩
    have h0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ _ hr).ne'
    have h1 : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    calc α * μ (closedBall x r) = μ (closedBall x r) * α := mul_comm _ _
      _ < μ (closedBall x r) * ((μ (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, u y ∂μ) :=
          (ENNReal.mul_lt_mul_iff_right h0 h1).2 h |> fun h => by simpa using h
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
  choose! r hr hrα using hex
  set S := {x | α < maxFn μ u x} with hS
  have hrI : ∀ x ∈ S, α * μ (closedBall x (r x)) < I := fun x hx =>
    (hrα x hx).trans_le (setLIntegral_le_lintegral _ _)
  set Q : ℝ := I.toReal / (α.toReal * c.toReal) with hQ
  have hrR : ∀ x ∈ S, r x ≤ Q + 1 := by
    intro x hx
    have h1 := hrI x hx
    rw [hball x (r x) (hr x hx).le] at h1
    have hfin : α * (ENNReal.ofReal (r x ^ n) * c) ≠ ∞ :=
      ENNReal.mul_ne_top hα' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc1)
    have h2 := (ENNReal.toReal_strict_mono hI h1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hr x hx; positivity)] at h2
    have hαpos : 0 < α.toReal := ENNReal.toReal_pos hα.ne' hα'
    have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc1
    have h3 : r x ^ n < Q := by
      rw [hQ, lt_div_iff₀ (mul_pos hαpos hcpos)]; nlinarith
    by_cases h : r x ≤ 1
    · have : 0 ≤ Q := div_nonneg ENNReal.toReal_nonneg (mul_pos hαpos hcpos).le
      linarith
    · push_neg at h
      have : r x ≤ r x ^ n := le_self_pow₀ h.le hn.ne'
      linarith
  obtain ⟨v, hvS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S (fun x : E => x) r (Q + 1) hrR 4 (by norm_num)
  have hcount : v.Countable := hdisj.countable_of_nonempty_interior fun a ha =>
    (nonempty_ball.2 (hr a (hvS ha))).mono ball_subset_interior_closedBall
  have hSsub : S ⊆ ⋃ b ∈ v, closedBall b (4 * r b) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := hcov x hx
    exact mem_biUnion hb (hxb (mem_closedBall_self (hr x hx).le))
  have hm : ∀ b ∈ v, MeasurableSet (closedBall b (r b)) := fun b _ => measurableSet_closedBall
  calc μ S ≤ μ (⋃ b ∈ v, closedBall b (4 * r b)) := measure_mono hSsub
    _ ≤ ∑' b : v, μ (closedBall (b : E) (4 * r b)) := measure_biUnion_le μ hcount _
    _ ≤ ∑' b : v, (4 ^ n * α⁻¹) * ∫⁻ y in closedBall (b : E) (r b), u y ∂μ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        have hb := hvS b.2
        have hrb := hr b hb
        have e1 : μ (closedBall (b : E) (4 * r b)) = 4 ^ n * μ (closedBall (b : E) (r b)) := by
          rw [hball _ _ (by positivity), hball _ _ hrb.le, mul_pow, ENNReal.ofReal_mul (by norm_num),
            ← mul_assoc]
          congr 2
          rw [show ((4:ℝ) ^ n) = ((4:ℝ≥0∞) ^ n).toReal by simp]
          simp
        rw [e1, mul_assoc]
        gcongr
        have := hrα b hb
        calc μ (closedBall (b : E) (r b)) = α⁻¹ * (α * μ (closedBall (b : E) (r b))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hα.ne' hα', one_mul]
          _ ≤ α⁻¹ * ∫⁻ y in closedBall (b : E) (r b), u y ∂μ := by gcongr
    _ = (4 ^ n * α⁻¹) * ∫⁻ y in ⋃ b ∈ v, closedBall b (r b), u y ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion hcount hm hdisj]
    _ ≤ (4 ^ n * α⁻¹) * I := by gcongr; exact setLIntegral_le_lintegral _ _
    _ = _ := rfl

theorem isOpen_lt_maxFn (u : E → ℝ≥0∞) (α : ℝ≥0∞) : IsOpen {x | α < maxFn μ u x} := by
  set n := Module.finrank ℝ E with hn_def
  set c := μ (ball (0:E) 1) with hc
  have hc0 : c ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hc1 : c ≠ ∞ := measure_ball_lt_top.ne
  have hball : ∀ (x : E) (r : ℝ), 0 ≤ r → μ (closedBall x r) = ENNReal.ofReal (r ^ n) * c :=
    fun x r hr => Measure.addHaar_closedBall μ x hr
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨r, hr, h⟩ := lt_maxFn_iff.1 hx
  set J := ∫⁻ y in closedBall x r, u y ∂μ with hJ
  have hlim : Tendsto (fun δ : ℝ => (ENNReal.ofReal ((r + δ) ^ n) * c)⁻¹ * J) (𝓝 0)
      (𝓝 ((ENNReal.ofReal (r ^ n) * c)⁻¹ * J)) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal ((r + δ) ^ n)) (𝓝 0) (𝓝 (ENNReal.ofReal (r ^ n))) := by
      have : Continuous fun δ : ℝ => ENNReal.ofReal ((r + δ) ^ n) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using this.tendsto 0
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hc1)
    have h3 := tendsto_inv_iff.2 h2
    refine ENNReal.Tendsto.mul_const h3 (Or.inl ?_)
    have : ENNReal.ofReal (r ^ n) * c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc1
    simpa using this
  have hlt : α < (ENNReal.ofReal (r ^ n) * c)⁻¹ * J := by rwa [← hball x r hr.le]
  obtain ⟨δ, hδ, hδpos⟩ := (((hlim.eventually (lt_mem_nhds hlt)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  rw [_root_.mem_nhds_iff]
  refine ⟨ball x δ, fun x' hx' => ?_, isOpen_ball, mem_ball_self hδpos⟩
  rw [mem_setOf_eq, lt_maxFn_iff]
  refine ⟨r + δ, by have : (0:ℝ) < δ := hδpos; linarith, ?_⟩
  refine lt_of_lt_of_le hδ ?_
  rw [← hball x' (r + δ) (by have : (0:ℝ) < δ := hδpos; linarith)]
  gcongr
  refine lintegral_mono_set ?_
  intro y hy
  rw [mem_closedBall] at hy ⊢
  have := mem_ball.1 hx'
  calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
    _ ≤ r + δ := by rw [dist_comm x x']; linarith

theorem ae_enorm_le_of_maxFn_le {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Integrable f μ) {α : ℝ≥0∞} (hα : α ≠ ∞) :
    ∀ᵐ x ∂μ, maxFn μ (fun y => ‖f y‖ₑ) x ≤ α → ‖f x‖ₑ ≤ α := by
  have hg : LocallyIntegrable (fun y => ‖f y‖) μ := hf.norm.locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hg 1] with x hx hM
  have hlim := hx (ι := ℝ) (l := 𝓝[>] 0) (fun _ => x) id (by simpa using tendsto_id) (by
    filter_upwards [self_mem_nhdsWithin] with j hj
    simp only [mem_closedBall, dist_self, one_mul, id]; exact le_of_lt hj)
  have hle : ∀ᶠ j in 𝓝[>] (0:ℝ), ⨍ y in closedBall x j, ‖f y‖ ∂μ ≤ α.toReal := by
    filter_upwards [self_mem_nhdsWithin] with j hj
    have hj' : 0 < j := hj
    have h0 : μ (closedBall x j) ≠ 0 := (measure_closedBall_pos μ _ hj').ne'
    have h1 : μ (closedBall x j) ≠ ∞ := measure_closedBall_lt_top.ne
    have hM' : (μ (closedBall x j))⁻¹ * ∫⁻ y in closedBall x j, ‖f y‖ₑ ∂μ ≤ α :=
      (le_iSup₂ (f := fun r (_ : r ∈ Ioi (0:ℝ)) => (μ (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂μ)
        j hj).trans hM
    have hJ : ∫⁻ y in closedBall x j, ‖f y‖ₑ ∂μ ≤ α * μ (closedBall x j) := by
      calc ∫⁻ y in closedBall x j, ‖f y‖ₑ ∂μ
          = μ (closedBall x j) * ((μ (closedBall x j))⁻¹ * ∫⁻ y in closedBall x j, ‖f y‖ₑ ∂μ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
        _ ≤ μ (closedBall x j) * α := by gcongr
        _ = _ := mul_comm _ _
    have hint : IntegrableOn (fun y => ‖f y‖) (closedBall x j) μ := hf.norm.integrableOn
    have hJ' : ∫ y in closedBall x j, ‖f y‖ ∂μ ≤ α.toReal * μ.real (closedBall x j) := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hα h1) hJ
      rw [ENNReal.toReal_mul] at this
      have e := integral_norm_eq_lintegral_enorm (μ := μ.restrict (closedBall x j)) hint.aestronglyMeasurable
      simp only [enorm_norm] at e
      rw [← e] at this
      simpa only [norm_norm, Measure.real] using this
    rw [setAverage_eq, smul_eq_mul]
    have hpos : 0 < μ.real (closedBall x j) := ENNReal.toReal_pos h0 h1
    rw [inv_mul_le_iff₀ hpos]
    rw [mul_comm]; exact hJ'
  have := le_of_tendsto hlim hle
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal α.toReal := ENNReal.ofReal_le_ofReal this
    _ = α := ENNReal.ofReal_toReal hα

end KineticRiesz.Impl.LaneI.RU1b
