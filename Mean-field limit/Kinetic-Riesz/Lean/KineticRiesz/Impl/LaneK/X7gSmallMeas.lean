module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszForce

/-!
# X7g node GP.4c, measurability facts for the small-velocity piece c7 (lane K)

Source l.8818-8822 (small velocities, group `min(|V_{a₁}z|, |V_{a₁}z - V_{a₁}z₀|) < 4`) and the
Lebesgue splitting of the time-integrated integrand in c7. The facts proved here:

* `continuous_charFlow_at`: `z ↦ Φ t z` is continuous for `t ∈ [0, b]` (from `charFlow_eq_flow_mp`, which
  gives `Φ t z = Y t z` with `Y` jointly continuous);
* `contDiff_f0`, `continuous_f0`, `measurable_f0`: the initial datum `f₀ = f 0` is `C^∞` (time slice of
  `IsSmoothRieszSolExt.smooth`, rewritten by `initial`);
* `measurableSet_group_lt`, `measurableSet_group_dyadic`: the group sets `{min(...) < c}` and
  `{W ≤ min(...) < 2W}` are measurable (the minimum is continuous);
* `measurable_enorm_rieszForce`: `x ↦ ‖rieszForce s x‖ₑ` is measurable;
* `measurable_timeIntegrand`: `z ↦ ofReal (‖rieszForce s (X_t z - X_t z₀)‖ * f₀ z)` is measurable;
* `measurable_group_indicator`: the indicator `G.indicator (ofReal ∘ f₀)` of a measurable group is measurable.

No hypothesis beyond the frozen carriers and the time range enters.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gMeas

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

variable {d : ℕ}

/-- `z ↦ Φ t z` is continuous for `t ∈ [0, b]`. -/
theorem continuous_charFlow_at {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    Continuous (fun z : Phase d => Φ t z) := by
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have e : (fun z : Phase d => Φ t z) = fun z => Y t z := funext fun z => hΦY t ht z
  rw [e]
  exact hYc.comp (continuous_const.prodMk continuous_id)

/-- The initial datum `f₀ = f 0` is `C^∞` on phase space. -/
theorem contDiff_f0 {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have h0 := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
    (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth
  rwa [hf'.initial] at h0

theorem continuous_f0 {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) : Continuous f₀ :=
  (contDiff_f0 hb hf).continuous

theorem measurable_f0 {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) : Measurable f₀ :=
  (continuous_f0 hb hf).measurable

/-- The stopping-rule quantity `min(|V_{a₁} z|, |V_{a₁} z - V_{a₁} z₀|)` is continuous in `z`. -/
theorem continuous_minVel {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) b) (z₀ : Phase d) :
    Continuous (fun z : Phase d => min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖) := by
  have hV : Continuous (fun z : Phase d => (Φ a₁ z).2) :=
    continuous_snd.comp (continuous_charFlow_at hs hb hf hΦ ha₁)
  exact hV.norm.min (hV.sub continuous_const).norm

/-- The group `{z | min(...) < c}` is open, hence measurable. -/
theorem measurableSet_group_lt {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) b) (z₀ : Phase d) (c : ℝ) :
    MeasurableSet {z : Phase d | min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < c} :=
  (isOpen_lt (continuous_minVel hs hb hf hΦ ha₁ z₀) continuous_const).measurableSet

/-- The dyadic group `{z | W ≤ min(...) < 2W}` is measurable. -/
theorem measurableSet_group_dyadic {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) b) (z₀ : Phase d) (W : ℝ) :
    MeasurableSet {z : Phase d | W ≤ min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ ∧
      min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * W} :=
  (measurableSet_le measurable_const (continuous_minVel hs hb hf hΦ ha₁ z₀).measurable).inter
    (measurableSet_lt (continuous_minVel hs hb hf hΦ ha₁ z₀).measurable measurable_const)

/-- `x ↦ ‖rieszForce s x‖ₑ` is measurable. -/
theorem measurable_enorm_rieszForce (s : ℝ) :
    Measurable (fun x : Pos d => ‖rieszForce s x‖ₑ) :=
  (KineticRiesz.Impl.LaneH.measurable_rieszForce (d := d) s).enorm

/-- The time-`t` integrand of c7 is measurable in the label `z`. -/
theorem measurable_timeIntegrand {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (z₀ : Phase d) :
    Measurable (fun z : Phase d =>
      ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)) := by
  have hc : Continuous (fun z : Phase d => Φ t z) := continuous_charFlow_at hs hb hf hΦ ht
  have hX : Measurable (fun z : Phase d => (Φ t z).1 - (Φ t z₀).1) :=
    ((continuous_fst.comp hc).sub continuous_const).measurable
  have hK : Measurable (fun z : Phase d => ‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖) :=
    ((KineticRiesz.Impl.LaneH.measurable_rieszForce (d := d) s).comp hX).norm
  exact (hK.mul (measurable_f0 hb hf)).ennreal_ofReal

/-- The indicator of a measurable group applied to `ofReal ∘ f₀` is measurable. -/
theorem measurable_group_indicator {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {G : Set (Phase d)}
    (hG : MeasurableSet G) :
    Measurable (G.indicator (fun z => ENNReal.ofReal (f₀ z))) :=
  ((measurable_f0 hb hf).ennreal_ofReal).indicator hG

end KineticRiesz.Impl.LaneK.X7gMeas
