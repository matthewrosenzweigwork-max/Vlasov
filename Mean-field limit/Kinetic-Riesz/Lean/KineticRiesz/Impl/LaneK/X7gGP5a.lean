module

public import KineticRiesz.Impl.LaneK.X7gJoint
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.X7gField

/-!
# X7g GP.5, helper H-a: the velocity bridge (lane K)

For `0 ≤ a ≤ t ≤ b` and a target label `z₀`, with `V_t z = (Φ t z).2` and `X_t z = (Φ t z).1`:

  `ofReal ‖V_t z₀ - V_a z₀‖ ≤ ∫⁻ u ∈ [a, t], ∫⁻ z, ofReal (‖rieszForce s (X_u z - X_u z₀)‖ * f₀ z)`.

Proof. The velocity of the characteristic of `z₀` has derivative `rieszFieldSmooth s (f u) (X_u z₀)`
(`IsSmoothCharFlow` with `κ = 1` and external field `0`). That field is continuous in `(u, x)` on `[0, b]`
(`continuous_iteratedFDeriv_rieszFieldSmooth_projIcc` at level `0`). The fundamental theorem of calculus
gives the velocity difference as a time integral. `field_lagrange` writes the field as
`∫ f₀ z • rieszForce s (x - X_u z)`, and `norm_integral_le_lintegral_norm` gives the pointwise bound.
Hypotheses: `0 < s`, `s + 1 < d`, compact support and nonnegativity of `f₀`. No mass, energy or envelope
premise is used.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gGP5a

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneK.X7gJoint (pr pr_eq_self continuous_charFlow_joint)

variable {d : ℕ}

/-- `rieszForce` is odd, so its norm is invariant under negation. -/
theorem norm_rieszForce_neg {s : ℝ} (y : Pos d) : ‖rieszForce s (-y)‖ = ‖rieszForce s y‖ := by
  simp only [rieszForce, norm_neg, norm_smul]

/-- The field along a characteristic is jointly continuous in `(u, x)` after projecting time to `[0, b]`. -/
theorem continuous_field_pr {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ)) {f₀ : Phase d → ℝ}
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    Continuous (fun p : ℝ × Pos d => rieszFieldSmooth s (f (pr b hb p.1)) p.2) := by
  have hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have h := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc
    hs hb hf'.smooth hf'.decay 0
  have key : (fun p : ℝ × Pos d => rieszFieldSmooth s (f (pr b hb p.1)) p.2)
      = (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)) ∘
          (fun p : ℝ × Pos d => iteratedFDeriv ℝ 0 (rieszFieldSmooth s (f (pr b hb p.1))) p.2) := by
    funext p
    simp [Function.comp, iteratedFDeriv_zero_apply]
  rw [key]
  exact (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.comp h

/-- Composition of a jointly continuous `g (u, x)` with a continuous `x = h u`. -/
theorem continuous_comp_pair {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {g : ℝ × Y → Z} (hg : Continuous g) {h : ℝ → Y} (hh : Continuous h) :
    Continuous (fun u => g (u, h u)) :=
  hg.comp (continuous_id.prodMk hh)

/-- The velocity of the characteristic of `z` has the frozen field as its derivative on `[0, b]`. -/
theorem hasDerivWithin_velocity {s : ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z : Phase d) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) b) :
    HasDerivWithinAt (fun u => (Φ u z).2) (rieszFieldSmooth s (f u) (Φ u z).1) (Icc 0 b) u := by
  have h := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
    (hΦ.2 z u hu)
  refine h.congr_deriv ?_
  simp

/-- The field along the characteristic of `z₀` is continuous in time on `[0, b]`. -/
theorem continuousOn_field_along {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ)) {f₀ : Phase d → ℝ}
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z₀ : Phase d) :
    ContinuousOn (fun u => rieszFieldSmooth s (f u) (Φ u z₀).1) (Icc 0 b) := by
  have hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hG := continuous_field_pr hs0 hsd hb hf
  have hc0 : Continuous (fun u : ℝ => Φ (pr b hb u) z₀) :=
    (continuous_charFlow_joint hs hb hf hΦ).comp (continuous_id.prodMk continuous_const)
  have hX : Continuous (fun u : ℝ => (Φ (pr b hb u) z₀).1) := continuous_fst.comp hc0
  have hFcont : Continuous (fun u : ℝ => rieszFieldSmooth s (f (pr b hb u)) (Φ (pr b hb u) z₀).1) :=
    continuous_comp_pair hG hX
  refine hFcont.continuousOn.congr (fun u hu => ?_)
  simp only [pr_eq_self hb hu]

/-- Pointwise bound of the field by the label integral: `field_lagrange` plus `norm_integral_le_lintegral_norm`. -/
theorem ofReal_norm_rieszFieldSmooth_le {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hc₀ : HasCompactSupport f₀) (hf0 : ∀ z, 0 ≤ f₀ z)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) b) (z₀ : Phase d) :
    ENNReal.ofReal ‖rieszFieldSmooth s (f u) (Φ u z₀).1‖ ≤
      ∫⁻ z, ENNReal.ofReal (‖rieszForce s ((Φ u z).1 - (Φ u z₀).1)‖ * f₀ z) := by
  rw [KineticRiesz.Impl.LaneD.X7g.field_lagrange hs0 hsd hb hf hΦ hc₀ hu]
  calc ENNReal.ofReal ‖∫ z, f₀ z • rieszForce s ((Φ u z₀).1 - (Φ u z).1)‖
      ≤ ENNReal.ofReal (∫⁻ z, ENNReal.ofReal ‖f₀ z • rieszForce s ((Φ u z₀).1 - (Φ u z).1)‖).toReal :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)
    _ ≤ ∫⁻ z, ENNReal.ofReal ‖f₀ z • rieszForce s ((Φ u z₀).1 - (Φ u z).1)‖ :=
        ENNReal.ofReal_toReal_le
    _ = ∫⁻ z, ENNReal.ofReal (‖rieszForce s ((Φ u z).1 - (Φ u z₀).1)‖ * f₀ z) := by
        refine lintegral_congr (fun z => ?_)
        have h := norm_rieszForce_neg (s := s) ((Φ u z₀).1 - (Φ u z).1)
        rw [neg_sub] at h
        rw [norm_smul, Real.norm_of_nonneg (hf0 z), ← h]
        congr 1
        ring

/-- H-a, the velocity bridge: the velocity change of the characteristic of `z₀` on `[a, t]` is bounded by
the time-integrated, label-integrated force. -/
theorem velocity_bridge {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hc₀ : HasCompactSupport f₀) (hf0 : ∀ z, 0 ≤ f₀ z)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (z₀ : Phase d) :
    ENNReal.ofReal ‖(Φ t z₀).2 - (Φ a z₀).2‖ ≤
      ∫⁻ u in Icc a t, ∫⁻ z, ENNReal.ofReal (‖rieszForce s ((Φ u z).1 - (Φ u z₀).1)‖ * f₀ z) := by
  have hIb : Icc a t ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha htb
  have hVc : ContinuousOn (fun u => (Φ u z₀).2) (Icc a t) := fun u hu =>
    (hasDerivWithin_velocity hΦ z₀ (hIb hu)).continuousWithinAt.mono hIb
  have hFc : ContinuousOn (fun u => rieszFieldSmooth s (f u) (Φ u z₀).1) (Icc a t) :=
    (continuousOn_field_along hs0 hsd hb hf hΦ z₀).mono hIb
  have hder : ∀ u ∈ Ioo a t,
      HasDerivAt (fun u => (Φ u z₀).2) (rieszFieldSmooth s (f u) (Φ u z₀).1) u := by
    intro u hu
    have hmem : u ∈ Icc (0 : ℝ) b := hIb (Ioo_subset_Icc_self hu)
    exact (hasDerivWithin_velocity hΦ z₀ hmem).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 htb))
  have hint : IntervalIntegrable (fun u => rieszFieldSmooth s (f u) (Φ u z₀).1) volume a t :=
    hFc.intervalIntegrable_of_Icc hat
  have hftc : ∫ u in a..t, rieszFieldSmooth s (f u) (Φ u z₀).1 = (Φ t z₀).2 - (Φ a z₀).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hVc hder hint
  have hnorm : ‖(Φ t z₀).2 - (Φ a z₀).2‖ ≤ ∫ u in a..t, ‖rieszFieldSmooth s (f u) (Φ u z₀).1‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hat
  have hIcc : IntegrableOn (fun u => ‖rieszFieldSmooth s (f u) (Φ u z₀).1‖) (Icc a t) :=
    hFc.norm.integrableOn_Icc
  calc ENNReal.ofReal ‖(Φ t z₀).2 - (Φ a z₀).2‖
      ≤ ENNReal.ofReal (∫ u in a..t, ‖rieszFieldSmooth s (f u) (Φ u z₀).1‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = ∫⁻ u in Icc a t, ENNReal.ofReal ‖rieszFieldSmooth s (f u) (Φ u z₀).1‖ := by
        rw [intervalIntegral.integral_of_le hat, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal hIcc (Filter.Eventually.of_forall fun u => norm_nonneg _)]
    _ ≤ ∫⁻ u in Icc a t, ∫⁻ z, ENNReal.ofReal (‖rieszForce s ((Φ u z).1 - (Φ u z₀).1)‖ * f₀ z) := by
        refine setLIntegral_mono' measurableSet_Icc (fun u hu => ?_)
        exact ofReal_norm_rieszFieldSmooth_le hs0 hsd hc₀ hf0 hb hf hΦ (hIb hu) z₀

end KineticRiesz.Impl.LaneK.X7gGP5a
