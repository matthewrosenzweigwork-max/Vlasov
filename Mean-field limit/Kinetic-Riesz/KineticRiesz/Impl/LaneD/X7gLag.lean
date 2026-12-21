module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.interactionPos

/-!
# X7g node GP.3, first step: the energy in Lagrangian coordinates (source l.8772-8781)

The energy argument of l.8772-8794 differentiates `E(t) = ∬ |v|² F_t` and `U(t) = (c/2) ∫ (g_s * ρ) ρ`
"in initial coordinates" (l.8783). Along a smooth solution with characteristic flow `Φ` (κ = 1), the flow is
measure preserving and `f_t ∘ Φ_t = f₀` (H's `charFlow_eq_flow_mp`), so
* `kineticPart (f t) = ∫ |V_t(z)|² f₀(z) dz`,
* `interactionPos s (f t) = ∬ g_s(X_t(z) - X_t(z')) f₀(z) f₀(z') dz dz'`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem measurable_rieszPotential (s : ℝ) : Measurable (rieszPotential (d := d) s) := by
  unfold rieszPotential
  split_ifs
  · exact (Real.measurable_log.comp measurable_norm).neg
  · exact (measurable_norm.pow_const _).div_const _

/-- Iterated form of a lintegral over a product of measure spaces. -/
theorem lintegral_vol_prod {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure β)] (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ x, ∫⁻ y, f (x, y) := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod f hf.aemeasurable

/-- The interaction functional as a phase-space double integral. -/
theorem interactionPos_eq_phase (s : ℝ) {F : Phase d → ℝ} (hF : Measurable F) :
    interactionPos s F = ∫⁻ q : Phase d × Phase d,
      ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1)) * ENNReal.ofReal (F q.1) *
        ENNReal.ofReal (F q.2) := by
  set G : Pos d × Pos d → ℝ≥0∞ := fun p => ENNReal.ofReal (rieszPotential s (p.1 - p.2)) with hGdef
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd))
  set a : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (F z) with hadef
  have ha : Measurable a := ENNReal.measurable_ofReal.comp hF
  set A : Pos d → ℝ≥0∞ := fun x => ∫⁻ v, a (x, v) with hAdef
  have hA : Measurable A := ha.lintegral_prod_right'
  have hGx : ∀ x : Pos d, Measurable fun x' : Pos d => G (x, x') := fun x => hG.comp measurable_prodMk_left
  have hax : ∀ x : Pos d, Measurable fun v : Pos d => a (x, v) := fun x => ha.comp measurable_prodMk_left
  -- left side, iterated
  have hL : interactionPos s F = ∫⁻ x, ∫⁻ x', G (x, x') * A x * A x' := by
    unfold interactionPos spatialDensityL
    exact lintegral_vol_prod (fun p : Pos d × Pos d => G p * A p.1 * A p.2)
      ((hG.mul (hA.comp measurable_fst)).mul (hA.comp measurable_snd))
  -- right side, iterated
  have hm : Measurable fun q : Phase d × Phase d => G (q.1.1, q.2.1) * a q.1 * a q.2 :=
    ((hG.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      (ha.comp measurable_fst)).mul (ha.comp measurable_snd)
  have hR : ∫⁻ q : Phase d × Phase d, G (q.1.1, q.2.1) * a q.1 * a q.2 =
      ∫⁻ x, ∫⁻ v, ∫⁻ z' : Phase d, G (x, z'.1) * a (x, v) * a z' := by
    rw [lintegral_vol_prod _ hm]
    exact lintegral_vol_prod (fun z : Phase d => ∫⁻ z' : Phase d, G (z.1, z'.1) * a z * a z')
      (hm.lintegral_prod_right')
  change interactionPos s F = ∫⁻ q : Phase d × Phase d, G (q.1.1, q.2.1) * a q.1 * a q.2
  rw [hL, hR]
  refine lintegral_congr fun x => ?_
  have hpt : ∀ x' : Pos d, G (x, x') * A x * A x' = ∫⁻ v, G (x, x') * a (x, v) * A x' := fun x' => by
    rw [lintegral_mul_const _ ((hax x).const_mul _), lintegral_const_mul _ (hax x)]
  simp_rw [hpt]
  rw [lintegral_lintegral_swap (((hGx x).comp measurable_fst).mul ((hax x).comp measurable_snd)
    |>.mul (hA.comp measurable_fst)).aemeasurable]
  refine lintegral_congr fun v => ?_
  have hpt2 : ∀ x' : Pos d, G (x, x') * a (x, v) * A x' = ∫⁻ v', G (x, x') * a (x, v) * a (x', v') :=
    fun x' => by rw [lintegral_const_mul _ (hax x')]
  simp_rw [hpt2]
  exact (lintegral_vol_prod (fun z' : Phase d => G (x, z'.1) * a (x, v) * a z')
    (((hGx x).comp measurable_fst).mul_const _ |>.mul ha)).symm

/-- **GP.3a (kinetic part).** -/
theorem kineticPart_eq_lagrange {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    kineticPart (f t) = ∫⁻ z, ENNReal.ofReal (‖(Φ t z).2‖ ^ 2 * f₀ z) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, Yi, -, -, -, hconst, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hc : Continuous (f t) := (LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  unfold kineticPart
  rw [← (hmp t).lintegral_comp (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [hconst t ht, hΦY t ht]

/-- **GP.3a (interaction part).** -/
theorem interactionPos_eq_lagrange {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    interactionPos s (f t) = ∫⁻ q : Phase d × Phase d,
      ENNReal.ofReal (rieszPotential s ((Φ t q.1).1 - (Φ t q.2).1)) * ENNReal.ofReal (f₀ q.1) *
        ENNReal.ofReal (f₀ q.2) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, Yi, -, -, -, hconst, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hc : Continuous (f t) := (LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  have hG : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (rieszPotential s (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd))
  rw [interactionPos_eq_phase s hc.measurable]
  have hm : ∀ g : Phase d → ℝ, Measurable g → Measurable fun q : Phase d × Phase d =>
      ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1)) * ENNReal.ofReal (g q.1) *
        ENNReal.ofReal (g q.2) := fun g hg => by
    have h1 : Measurable fun q : Phase d × Phase d => ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1)) :=
      ENNReal.measurable_ofReal.comp ((measurable_rieszPotential s).comp
        (measurable_fst.fst.sub measurable_snd.fst))
    exact (h1.mul (ENNReal.measurable_ofReal.comp (hg.comp measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (hg.comp measurable_snd))
  have hYm : Measurable (Y t) := (hmp t).measurable
  have hc0 : Measurable f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rw [hf'.initial] at h0
    exact h0.measurable
  have hm' : Measurable fun q : Phase d × Phase d =>
      ENNReal.ofReal (rieszPotential s ((Y t q.1).1 - (Y t q.2).1)) * ENNReal.ofReal (f₀ q.1) *
        ENNReal.ofReal (f₀ q.2) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_rieszPotential s).comp
      ((hYm.comp measurable_fst).fst.sub (hYm.comp measurable_snd).fst))).mul
      (ENNReal.measurable_ofReal.comp (hc0.comp measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (hc0.comp measurable_snd))
  simp only [hΦY t ht]
  rw [lintegral_vol_prod _ (hm (f t) hc.measurable), lintegral_vol_prod _ hm']
  rw [← (hmp t).lintegral_comp (hm (f t) hc.measurable).lintegral_prod_right']
  refine lintegral_congr fun z => ?_
  have hmz : Measurable fun z' : Phase d =>
      ENNReal.ofReal (rieszPotential s ((Y t z).1 - z'.1)) * ENNReal.ofReal (f t (Y t z)) *
        ENNReal.ofReal (f t z') :=
    ((ENNReal.measurable_ofReal.comp ((measurable_rieszPotential s).comp
      (measurable_const.sub measurable_fst))).mul_const _).mul
      (ENNReal.measurable_ofReal.comp hc.measurable)
  simp only
  rw [← (hmp t).lintegral_comp hmz]
  refine lintegral_congr fun z' => ?_
  rw [hconst t ht, hconst t ht]

end KineticRiesz.Impl.LaneD.X7g
