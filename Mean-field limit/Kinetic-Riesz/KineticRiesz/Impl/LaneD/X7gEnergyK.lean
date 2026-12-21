module

public import KineticRiesz.Impl.LaneD.X7gLag
public import KineticRiesz.Impl.LaneD.X7gEnergy

/-!
# X7g node GP.3, output in the frozen carrier `kineticPart` (source l.8772-8790)

`kineticPart (f t) ≤ ∫ |v|² f₀ + ∬ g_s(x - x') f₀ f₀` on the whole smooth interval: `X7gLag` (initial coordinates)
and `X7gEnergy` (conservation and positivity). The bound depends on `f₀` only through its initial energy.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.3 (output, frozen carrier).** For nonnegative compactly supported data, `0 < s`, `s + 1 < d`, along a
smooth solution on `[0,b]` with a characteristic flow (κ = 1), the kinetic part of the energy stays bounded by the
initial energy for every `t ∈ [0,b]` (l.8772-8790: "the second velocity moment `E(t)` is uniformly bounded"). -/
theorem kineticPart_le_initial_energy {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    kineticPart (f t) ≤ ENNReal.ofReal ((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hΦt : Φ t = Y t := funext (hΦY t ht)
  have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable fun z => ‖(Φ t z).2‖ ^ 2 * f₀ z := by
    rw [hΦt]
    exact ((hYt.snd.norm.pow 2).mul hf0c).integrable_of_hasCompactSupport hc₀.mul_left
  rw [kineticPart_eq_lagrange hs hb hf hΦ ht,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hf0 z))]
  exact ENNReal.ofReal_le_ofReal (kinetic_le_initial_energy hs0 hsd hf0 hb hf hΦ hc₀ ht)

end KineticRiesz.Impl.LaneD.X7g
