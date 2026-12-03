import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.PhasePos
import TerminalFieldCoulomb.Frozen.PhaseVel
import TerminalFieldCoulomb.Glassey.Classical.Liouville

/-!
# The Vlasov characteristics

Glassey §4.2.1–4.2.2, eqs. (4.3)–(4.9) (supporting estimate `g_char_measure`).

For a spatial field `E : ℝ → Space → Space` the characteristic system (4.3) is the ODE on phase
space `Ẋ = V, V̇ = E(s, X)`, i.e. the flow of `charField E s (x, v) = (v, E s x)`.

* `IsLipSpaceField E → IsLipField (charField E)`: global characteristics.
* `IsC1SpaceField E DE → IsC1Field (charField E) (charDeriv DE)` with trace-free derivative:
  the characteristic flow preserves Lebesgue measure on `ℝ⁶` (Liouville).
* `transport_const`: a `C¹` solution on `[0, ∞) × ℝ⁶` of `∂ₜu + b·∇u = 0` (in the frozen
  `fderivWithin` form) is constant along the flow of `b` on `[0, T]` ((4.4)).
* `integral_transport`: the change of variables (4.6).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function MeasureTheory
open scoped NNReal ENNReal

/-- A direct `ContinuousSMul ℝ Phase` instance: synthesizing it through the generic search
times out (elaboration of `HasDerivAt` for `Phase`-valued curves). Definitionally the canonical
one. -/
scoped instance instContinuousSMulPhase : ContinuousSMul ℝ Phase :=
  NormedSpace.toIsBoundedSMul.continuousSMul

theorem phase_pos_vel (z : Phase) : phase z.pos z.vel = z := rfl

@[simp] theorem pos_phase (x v : Space) : (phase x v).pos = x := rfl

@[simp] theorem vel_phase (x v : Space) : (phase x v).vel = v := rfl

theorem norm_pos_le (z : Phase) : ‖z.pos‖ ≤ ‖z‖ := WithLp.norm_fst_le (x := z)

theorem norm_vel_le (z : Phase) : ‖z.vel‖ ≤ ‖z‖ := WithLp.norm_snd_le (x := z)

theorem norm_phase_le (x v : Space) : ‖phase x v‖ ≤ ‖x‖ + ‖v‖ := by
  have e : phase x v = WithLp.toLp 2 (x, (0 : Space)) + WithLp.toLp 2 ((0 : Space), v) := by
    rw [← WithLp.toLp_add]; simp [phase]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

theorem norm_phase_zero (x : Space) : ‖phase x 0‖ = ‖x‖ :=
  WithLp.norm_toLp_fst (p := 2) (β := Space) (x := x)

theorem phase_add_phase (x v x' v' : Space) :
    phase x v + phase x' v' = phase (x + x') (v + v') := rfl

theorem phase_sub (x v x' v' : Space) : phase x v - phase x' v' = phase (x - x') (v - v') := rfl

theorem pos_sub (z z' : Phase) : (z - z').pos = z.pos - z'.pos := rfl

theorem vel_sub (z z' : Phase) : (z - z').vel = z.vel - z'.vel := rfl

/-- `phase` as a continuous linear equivalence `Space × Space ≃L Phase`. -/
noncomputable def phaseL : (Space × Space) ≃L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm

@[simp] theorem phaseL_apply (p : Space × Space) : phaseL p = phase p.1 p.2 := rfl

/-- Position projection as a continuous linear map. -/
noncomputable def posL : Phase →L[ℝ] Space := WithLp.fstL 2 ℝ Space Space

/-- Velocity projection as a continuous linear map. -/
noncomputable def velL : Phase →L[ℝ] Space := WithLp.sndL 2 ℝ Space Space

@[simp] theorem posL_apply (z : Phase) : posL z = z.pos := rfl

@[simp] theorem velL_apply (z : Phase) : velL z = z.vel := rfl

theorem continuous_pos : Continuous fun z : Phase => z.pos := posL.continuous

theorem continuous_vel : Continuous fun z : Phase => z.vel := velL.continuous

/-- The characteristic vector field (4.3): `(x, v) ↦ (v, E s x)`. -/
noncomputable def charField (E : ℝ → Space → Space) : ℝ → Phase → Phase :=
  fun s z => phase z.vel (E s z.pos)

/-- Its spatial derivative: `(dx, dv) ↦ (dv, DE dx)`. -/
noncomputable def charDeriv (DE : ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Phase → Phase →L[ℝ] Phase :=
  fun s z => (phaseL : (Space × Space) →L[ℝ] Phase).comp (velL.prod ((DE s z.pos).comp posL))

/-- A jointly continuous spatial field, Lipschitz in `x` uniformly on bounded time intervals. -/
structure IsLipSpaceField (E : ℝ → Space → Space) : Prop where
  continuous : Continuous (uncurry E)
  lipschitz : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (E t)

/-- A `C¹` spatial field. -/
structure IsC1SpaceField (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space) :
    Prop extends IsLipSpaceField E where
  hasFDerivAt : ∀ t x, HasFDerivAt (E t) (DE t x) x
  continuous_deriv : Continuous (uncurry DE)

theorem IsLipSpaceField.isLipField {E : ℝ → Space → Space} (hE : IsLipSpaceField E) :
    IsLipField (charField E) := by
  refine ⟨?_, fun T => ?_⟩
  · show Continuous fun p : ℝ × Phase => phase p.2.vel (E p.1 p.2.pos)
    exact phaseL.continuous.comp ((continuous_vel.comp continuous_snd).prodMk
      (hE.continuous.comp (continuous_fst.prodMk (continuous_pos.comp continuous_snd))))
  · obtain ⟨K, hK⟩ := hE.lipschitz T
    refine ⟨1 + K, fun t ht => LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    simp only [charField, phase_sub]
    have h1 := (hK t ht).dist_le_mul z.pos z'.pos
    rw [dist_eq_norm, dist_eq_norm, ← pos_sub] at h1
    refine (norm_phase_le _ _).trans ?_
    have h2 := norm_vel_le (z - z')
    have h3 := norm_pos_le (z - z')
    rw [vel_sub] at h2
    push_cast
    nlinarith [K.2]

theorem IsC1SpaceField.isC1Field {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) :
    IsC1Field (charField E) (charDeriv DE) := by
  refine ⟨hE.toIsLipSpaceField.isLipField, fun t z => ?_, ?_⟩
  · have h1 : HasFDerivAt (fun z : Phase => (z.vel, E t z.pos))
        (velL.prod ((DE t z.pos).comp posL)) z :=
      velL.hasFDerivAt.prodMk ((hE.hasFDerivAt t z.pos).comp z posL.hasFDerivAt)
    exact (phaseL : (Space × Space) →L[ℝ] Phase).hasFDerivAt.comp z h1
  · show Continuous fun p : ℝ × Phase =>
      (phaseL : (Space × Space) →L[ℝ] Phase).comp (velL.prod ((DE p.1 p.2.pos).comp posL))
    refine continuous_const.clm_comp ?_
    have h : Continuous fun p : ℝ × Phase => (velL, (DE p.1 p.2.pos).comp posL) :=
      continuous_const.prodMk (Continuous.clm_comp
        (hE.continuous_deriv.comp (continuous_fst.prodMk (continuous_pos.comp continuous_snd)))
        continuous_const)
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp h

theorem trace_charDeriv (DE : ℝ → Space → Space →L[ℝ] Space) (s : ℝ) (z : Phase) :
    LinearMap.trace ℝ Phase (charDeriv DE s z : Phase →ₗ[ℝ] Phase) = 0 := by
  set P : Space × Space →ₗ[ℝ] Phase := ((phaseL : (Space × Space) →L[ℝ] Phase) :
    (Space × Space) →ₗ[ℝ] Phase)
  set A : Space →ₗ[ℝ] Space := (DE s z.pos : Space →ₗ[ℝ] Space)
  have e : (charDeriv DE s z : Phase →ₗ[ℝ] Phase) =
      (P ∘ₗ LinearMap.inl ℝ Space Space) ∘ₗ (velL : Phase →ₗ[ℝ] Space) +
        (P ∘ₗ LinearMap.inr ℝ Space Space) ∘ₗ (A ∘ₗ (posL : Phase →ₗ[ℝ] Space)) := by
    apply LinearMap.ext; intro w
    simp only [charDeriv, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    simp [P, A, phase_add_phase]
  rw [e, map_add, LinearMap.trace_comp_comm' (velL : Phase →ₗ[ℝ] Space),
    LinearMap.trace_comp_comm' (A ∘ₗ (posL : Phase →ₗ[ℝ] Space))]
  have h1 : (velL : Phase →ₗ[ℝ] Space) ∘ₗ (P ∘ₗ LinearMap.inl ℝ Space Space) = 0 := by
    apply LinearMap.ext; intro a; simp [P]
  have h2 : (A ∘ₗ (posL : Phase →ₗ[ℝ] Space)) ∘ₗ (P ∘ₗ LinearMap.inr ℝ Space Space) = 0 := by
    apply LinearMap.ext; intro a; simp [P]
  rw [h1, h2]; simp

/-- **Liouville / measure preservation** for the characteristic flow (Glassey §4.2.2): the map
`(x, v) ↦ (X, V)(t, t₀, x, v)` preserves Lebesgue measure on `ℝ⁶`. -/
theorem IsC1SpaceField.measurePreserving_flow {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) (t₀ t : ℝ) :
    MeasurePreserving (fun z => hE.isC1Field.lip.flow t₀ z t) volume volume :=
  hE.isC1Field.measurePreserving_flow (E := Phase) (trace_charDeriv DE) (volume : Measure Phase)
    t₀ t

section Transport

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- **`f` is constant along characteristics** ((4.4)). A function `u` that is `C¹` on
`[0, ∞) × ℝ⁶` and satisfies the transport equation `∂ₜu + b·∇u = 0` on `[0, T]` in the frozen
`fderivWithin` form is constant along the flow of `b` on `[0, T]`. -/
theorem transport_const {u : ℝ → P → ℝ}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × P => u p.1 p.2) (Ici 0 ×ˢ univ))
    {b : ℝ → P → P} (hb : IsLipField b) {T : ℝ}
    (heq : ∀ t ∈ Icc 0 T, ∀ z,
      fderivWithin ℝ (fun p : ℝ × P => u p.1 p.2) (Ici 0 ×ˢ univ) (t, z) (1, b t z) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (z : P) :
    ∀ s ∈ Icc 0 T, u s (hb.flow t₀ z s) = u t₀ z := by
  set U : ℝ × P → ℝ := fun p => u p.1 p.2
  set γ := hb.flow t₀ z
  set φ : ℝ → ℝ := fun s => u s (γ s)
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ 0 (Icc 0 T) s := by
    intro s hs
    have hmem : (s, γ s) ∈ Ici (0 : ℝ) ×ˢ (univ : Set P) := ⟨hs.1, trivial⟩
    have hU : HasFDerivWithinAt U (fderivWithin ℝ U (Ici 0 ×ˢ univ) (s, γ s))
        (Ici 0 ×ˢ univ) (s, γ s) :=
      ((hu.differentiableOn one_ne_zero) _ hmem).hasFDerivWithinAt
    have hc : HasDerivWithinAt (fun r => (r, γ r)) (1, b s (γ s)) (Icc 0 T) s :=
      ((hasDerivAt_id s).prodMk (hb.hasDerivAt_flow t₀ z s)).hasDerivWithinAt
    have hmaps : MapsTo (fun r => (r, γ r)) (Icc 0 T) (Ici (0 : ℝ) ×ˢ (univ : Set P)) :=
      fun r hr => ⟨hr.1, trivial⟩
    have := hU.comp_hasDerivWithinAt s hc hmaps
    rw [heq s hs] at this
    exact this
  have hc : ContinuousOn φ (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc (fun s hs =>
    (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
  intro s hs
  have h1 := hconst s hs
  have h2 := hconst t₀ ht₀
  have h3 : φ t₀ = u t₀ z := by simp [φ, γ]
  rw [show u s (γ s) = φ s from rfl, h1, ← h2, h3]

/-- The change of variables (4.6): for `s, t ∈ [0, T]`,
`∫ u(s, ·) σ = ∫ u(t, z) σ((X, V)(s, t, z)) dz`. -/
theorem integral_transport {u : ℝ → Phase → ℝ}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ))
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {T : ℝ}
    (heq : ∀ t ∈ Icc 0 T, ∀ z, fderivWithin ℝ (fun p : ℝ × Phase => u p.1 p.2)
      (Ici 0 ×ˢ univ) (t, z) (1, charField E t z) = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (σ : Phase → ℝ) :
    ∫ y, u s y * σ y = ∫ z, u t z * σ (hE.isC1Field.lip.flow t z s) := by
  have hcv := hE.isC1Field.integral_comp_flow (trace_charDeriv DE) volume t s
    (fun y => u s y * σ y)
  rw [← hcv]
  congr 1
  funext z
  rw [transport_const hu hE.isC1Field.lip heq ht z s hs]

end Transport

end TerminalFieldCoulomb.Glassey
