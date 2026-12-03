import Mathlib
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Classical.Characteristics
import TerminalFieldCoulomb.Glassey.Classical.FlowC1

/-!
# The linear Vlasov equation with a prescribed `C¹` field

Building block for `g_local_existence` (each iterate of (4.35) solves
`∂ₜf + v·∇ₓf + E·∇ᵥf = 0`, `f(0) = f₀`, with a given field) and `g_support_compact` /
`g_class_membership` (frozen `C¹` form and phase-space support bound (4.3)–(4.4)).

For an `IsC1SpaceField E DE` and a `C¹` datum `f₀`, `u(t, z) = f₀((X, V)(0, t, z))`:

* `IsC1SpaceField.linearVlasov`: `u` is `C¹` on `[0, ∞) × ℝ⁶`, `u 0 = f₀`, and satisfies the
  equation in the frozen `fderivWithin` form;
* `IsC1SpaceField.linearVlasov_support`: if `f₀` vanishes off `{‖x‖ ≤ R₀, ‖v‖ ≤ R₀}` and
  `‖E‖ ≤ M` on `[0, T]`, then on `[0, T]` the support of `u` lies in
  `{‖v‖ ≤ R₀ + M t, ‖x‖ ≤ R₀ + t (R₀ + M t)}` ((4.3)–(4.4)).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- The linear Vlasov equation with a `C¹` field, in the frozen form. -/
theorem IsC1SpaceField.linearVlasov (hE : IsC1SpaceField E DE) {f₀ : Phase → ℝ}
    (h0 : ContDiff ℝ 1 f₀) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => f₀ (hE.isC1Field.lip.flow p.1 p.2 0)) (Ici 0 ×ˢ univ) ∧
      (fun z => f₀ (hE.isC1Field.lip.flow 0 z 0)) = f₀ ∧
      ∀ t, 0 ≤ t → ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => f₀ (hE.isC1Field.lip.flow p.1 p.2 0))
          (Ici 0 ×ˢ univ) (t, phase x v) (1, phase v (E t x)) = 0 := by
  obtain ⟨hC, hinit, heq⟩ := hE.isC1Field.transport_solution h0
  refine ⟨hC.contDiffOn, funext hinit, fun t ht x v => ?_⟩
  have hS : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ×ˢ (univ : Set Phase)) (t, phase x v) :=
    ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ) _ ⟨ht, trivial⟩
  rw [((hC.differentiable one_ne_zero) (t, phase x v)).fderivWithin hS]
  exact heq (t, phase x v)

/-- Support bound for the linear Vlasov solution ((4.3)–(4.4)). -/
theorem IsC1SpaceField.linearVlasov_support (hE : IsC1SpaceField E DE) {f₀ : Phase → ℝ}
    {R₀ M T : ℝ} (hM0 : 0 ≤ M)
    (hsupp : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀)
    (hM : ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x v, f₀ (hE.isC1Field.lip.flow t (phase x v) 0) ≠ 0 →
      ‖v‖ ≤ R₀ + M * t ∧ ‖x‖ ≤ R₀ + t * (R₀ + M * t) := by
  intro t ht x v hne
  set b := hE.isC1Field.lip
  set z₀ := b.flow t (phase x v) 0
  have h0 := hsupp z₀.pos z₀.vel hne
  set γ := b.flow 0 z₀
  have hγt : γ t = phase x v := b.flow_flow_self t (phase x v) 0
  have hγ0 : γ 0 = z₀ := b.flow_self 0 z₀
  have hd : ∀ r, HasDerivAt γ (phase (γ r).vel (E r (γ r).pos)) r := b.hasDerivAt_flow 0 z₀
  have hvel : ∀ r, HasDerivAt (fun r => (γ r).vel) (E r (γ r).pos) r := fun r =>
    velL.hasFDerivAt.comp_hasDerivAt r (hd r)
  have hpos : ∀ r, HasDerivAt (fun r => (γ r).pos) (γ r).vel r := fun r =>
    posL.hasFDerivAt.comp_hasDerivAt r (hd r)
  -- velocity
  have hV : ∀ r ∈ Icc 0 t, ‖(γ r).vel - (γ 0).vel‖ ≤ M * (r - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun r _ => (hvel r).hasDerivWithinAt)
      (fun r hr => hM r ⟨hr.1, hr.2.le.trans ht.2⟩ _)
  have hVb : ∀ r ∈ Icc 0 t, ‖(γ r).vel‖ ≤ R₀ + M * t := by
    intro r hr
    have h1 := hV r hr
    have h2 := norm_le_insert' (γ r).vel (γ 0).vel
    rw [hγ0] at h1 h2
    nlinarith [h0.2, hr.2]
  -- position
  have hX : ∀ r ∈ Icc 0 t, ‖(γ r).pos - (γ 0).pos‖ ≤ (R₀ + M * t) * (r - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun r _ => (hpos r).hasDerivWithinAt)
      (fun r hr => hVb r ⟨hr.1, hr.2.le⟩)
  have hvt := hVb t ⟨ht.1, le_rfl⟩
  have hxt := hX t ⟨ht.1, le_rfl⟩
  rw [hγt] at hvt hxt
  rw [hγ0] at hxt
  simp only [pos_phase, vel_phase] at hvt hxt
  refine ⟨hvt, ?_⟩
  have h2 := norm_le_insert' x z₀.pos
  nlinarith [h0.1]

/-- The linear Vlasov solution has locally bounded phase-space support, if `f₀` has bounded
support and `E` is bounded on every `[0, T] × ℝ³`. -/
theorem IsC1SpaceField.linearVlasov_hasLocallyBoundedSupport (hE : IsC1SpaceField E DE)
    {f₀ : Phase → ℝ} {R₀ : ℝ} (hsupp : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀)
    (hMb : ∀ T, ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ M) :
    HasLocallyBoundedSupport fun t z => f₀ (hE.isC1Field.lip.flow t z 0) := by
  intro T
  obtain ⟨M, hM0, hM⟩ := hMb T
  refine ⟨(|R₀| + M * |T|) + |T| * (|R₀| + M * |T|), fun t ht x v hne => ?_⟩
  obtain ⟨h1, h2⟩ := hE.linearVlasov_support hM0 hsupp hM t ht x v hne
  have hT : t ≤ |T| := ht.2.trans (le_abs_self T)
  have hR : R₀ ≤ |R₀| := le_abs_self R₀
  have hB : 0 ≤ |R₀| + M * |T| := by positivity
  have hMt : M * t ≤ M * |T| := mul_le_mul_of_nonneg_left hT hM0
  have hin : R₀ + M * t ≤ |R₀| + M * |T| := by linarith
  have hprod : t * (R₀ + M * t) ≤ |T| * (|R₀| + M * |T|) := by
    calc t * (R₀ + M * t) ≤ t * (|R₀| + M * |T|) := mul_le_mul_of_nonneg_left hin ht.1
      _ ≤ |T| * (|R₀| + M * |T|) := mul_le_mul_of_nonneg_right hT hB
  have hpos : 0 ≤ |T| * (|R₀| + M * |T|) := by positivity
  have hpos' : 0 ≤ M * |T| := by positivity
  constructor
  · linarith
  · linarith

end TerminalFieldCoulomb.Glassey
