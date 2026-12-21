module

public import KineticRiesz.Impl.LaneD.X7gEnergy

/-!
# X7g node GP.4c, sub-step c1: mass of a dyadic velocity group (source l.8826)

"Each has mass at most `C W^{-2}` by the kinetic energy": labels whose velocity at the left endpoint is at least
`W` carry `f₀`-mass at most `E₀ / W²`, with `E₀` the initial energy (`X7gEnergy.kinetic_le_initial_energy`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.4c, sub-step c1 (group mass, l.8826: "Each has mass at most `C W^{-2}` by the kinetic energy").**
Labels whose velocity at time `a₁` is at least `W` carry `f₀`-mass at most `E₀ / W²`, `E₀` the initial energy. -/
theorem group_mass_le {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {a₁ : ℝ}
    (ha₁ : a₁ ∈ Icc (0 : ℝ) b) {W : ℝ} (hW : 0 < W) {G : Set (Phase d)} (hG : MeasurableSet G)
    (hGW : ∀ z ∈ G, W ≤ ‖(Φ a₁ z).2‖) :
    ∫ z in G, f₀ z ≤ ((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) / W ^ 2 := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hf0i : Integrable f₀ := hf0c.integrable_of_hasCompactSupport hc₀
  have hΦt : Φ a₁ = Y a₁ := funext (hΦY a₁ ha₁)
  have hYt : Continuous (Y a₁) := hYc.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable fun z => ‖(Φ a₁ z).2‖ ^ 2 * f₀ z := by
    rw [hΦt]
    exact ((hYt.snd.norm.pow 2).mul hf0c).integrable_of_hasCompactSupport hc₀.mul_left
  have hE := kinetic_le_initial_energy hs0 hsd hf0 hb hf hΦ hc₀ ha₁
  have hW2 : 0 < W ^ 2 := by positivity
  rw [le_div_iff₀ hW2]
  calc (∫ z in G, f₀ z) * W ^ 2 = ∫ z in G, W ^ 2 * f₀ z := by
        rw [integral_const_mul, mul_comm]
    _ ≤ ∫ z in G, ‖(Φ a₁ z).2‖ ^ 2 * f₀ z := by
        refine setIntegral_mono_on (hf0i.integrableOn.const_mul _) hint.integrableOn hG fun z hz => ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW.le (hGW z hz) 2) (hf0 z)
    _ ≤ ∫ z, ‖(Φ a₁ z).2‖ ^ 2 * f₀ z :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun z =>
          mul_nonneg (sq_nonneg _) (hf0 z))
    _ ≤ _ := hE

end KineticRiesz.Impl.LaneD.X7g
