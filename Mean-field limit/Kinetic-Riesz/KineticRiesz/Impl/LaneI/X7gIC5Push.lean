module

public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import KineticRiesz.Impl.LaneI.X7gIC3Flow
public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# X7g IC.5a, transport by the flow with the Galilean shift

`push_gen`: `∫ g(Y_t^{-1} w) G(w) dw = ∫ g(z) G(Φ_t z) dz` for any `g`, `G` (measure-preserving flow with inverse `Yi`).
`label_data`: a jointly continuous version of `Yi` and the uniform support/size bounds of `f₀ ∘ Yi_t`.
`label_integral`: `∫ h_t G = ∫ (1_H f₀)(z) G(Φ_t z - (tν, ν)) dz` for the label density `h_t`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5Push

open Set MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC5

variable {d : ℕ}

theorem push_gen {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) (g G : Phase d → ℝ) :
    ∫ w, g (Yi t w) * G w = ∫ z, g z * G (Φ t z) := by
  obtain ⟨Y, Yi', hYc, hYic, hinv, -, hΦY, hmp⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  obtain ⟨e, he⟩ : ∃ e : Phase d ≃ₜ Phase d, ∀ z, e z = Y t z :=
    ⟨{ toFun := Y t
       invFun := Yi' t
       left_inv := (hinv t).1
       right_inv := (hinv t).2
       continuous_toFun := hYc.comp (continuous_const.prodMk continuous_id)
       continuous_invFun := hYic.comp (continuous_const.prodMk continuous_id) }, fun _ => rfl⟩
  have hmpe : MeasurePreserving e volume volume := by
    have : (e : Phase d → Phase d) = Y t := funext he
    rw [this]
    exact hmp t
  have h1 := hmpe.integral_comp e.measurableEmbedding (fun w => g (Yi t w) * G w)
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [he, ← hΦY t ht z, (hYi t ht).1 z]

/-- A jointly continuous version `Yc` of the inverse flow, and uniform support/size bounds for `f₀ ∘ Yi_t`. -/
theorem label_data {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w) :
    ∃ (Yc : ℝ → Phase d → Phase d) (R C : ℝ), Continuous (fun p : ℝ × Phase d => Yc p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ w, Yi t w = Yc t w) ∧ 0 ≤ R ∧ 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ w, (f₀ (Yi t w) ≠ 0 → ‖w‖ ≤ R) ∧ f₀ (Yi t w) ≤ C := by
  obtain ⟨R, C, hR0, hC0, hnn, hsupp, hbd, -⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC3Flow.flow_facts hs hf0 hc₀ hb hf hΦ
  obtain ⟨Y, Yi', hYc, hYic, hinv, hconst, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hYY : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Yi t w = Yi' t w := fun t ht w => by
    have h1 := (hYi t ht).1 (Yi' t w)
    rw [hΦY t ht, (hinv t).2 w] at h1
    exact h1
  have key : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, f t w = f₀ (Yi t w) := fun t ht w => by
    have h := hconst t ht (Yi t w)
    rw [← hΦY t ht (Yi t w), (hYi t ht).2 w] at h
    exact h
  refine ⟨Yi', R, C, hYic, hYY, hR0, hC0, fun t ht w => ⟨fun h => ?_, ?_⟩⟩
  · refine hsupp t ht w ?_
    rw [key t ht w]
    exact h
  · rw [← key t ht w]
    exact hbd t ht w

/-- The flow is continuous in `z` at each time of `[0,b]`. -/
theorem continuous_flow {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    Continuous (Φ t) := by
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have : Φ t = Y t := funext (hΦY t ht)
  rw [this]
  exact hYc.comp (continuous_const.prodMk continuous_id)

theorem galShift_eq (ν : Pos d) (t : ℝ) (w : Phase d) : galShift ν t w = w + (t • ν, ν) := rfl

/-- The label density integrated against `G` is the flow transport of `1_H f₀` against `G ∘ (· - (tν, ν))`. -/
theorem label_integral {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    (H : Set (Phase d)) (ν : Pos d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (G : Phase d → ℝ) :
    ∫ w, labelDensity H f₀ Yi ν t w * G w =
      ∫ z, H.indicator f₀ z * G (Φ t z - (t • ν, ν)) := by
  have h1 : ∫ w, labelDensity H f₀ Yi ν t w * G w =
      ∫ w, H.indicator f₀ (Yi t w) * G (w - (t • ν, ν)) := by
    haveI : (volume : Measure (Phase d)).IsAddLeftInvariant :=
      inferInstanceAs ((volume.prod volume : Measure (Pos d × Pos d)).IsAddLeftInvariant)
    rw [← integral_add_left_eq_self (fun w => H.indicator f₀ (Yi t w) * G (w - (t • ν, ν)))
      ((t • ν, ν) : Phase d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [labelDensity, galShift_eq, add_comm w, add_sub_cancel_left]
  rw [h1]
  exact push_gen hs hb hf hΦ hYi ht (H.indicator f₀) (fun w => G (w - (t • ν, ν)))

end KineticRiesz.Impl.LaneI.X7gIC5Push
