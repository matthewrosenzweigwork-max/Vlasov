module

public import KineticRiesz.Impl.LaneA.LemEstRot
public import KineticRiesz.Impl.LaneA.ThClassWithinGrid
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Frozen.LaneF.IsCompFlow

/-!
# lem:est LE-9a (I), part 2 (author A): the conjugated comparison flow

"All `μ_{i,t}` are invariant" (l.3983). For a plane rotation `O = O_β` (acting on phase space by
`phaseRotation`), rotation-invariant data `f₀`, and a rotation-invariant cutoff `ζ`, the conjugated flow
`Ψ^β_{i,t,u} = O⁻¹ ∘ Ψ_{i,t,u} ∘ O` is again in `IsCompFlow`:
- `S_i` is equivariant (`selfForce_rot`): the rotations commute (`O_γ O_β = O_{γ+β}`) and `K_s` is equivariant;
- `μ^β_{i,t} = μ_{i,t} ∘ O` (`compDens_conj`), hence `F^β_u = O⁻¹ (F_u ∘ O)` (`compField_conj`, change of
  variables with the measure-preserving `O`);
- the `C²` bounds and supports are unchanged since `O` is a linear isometry.
Uniqueness in the class (`LemEstUniq`) then gives (I) (`LemEstInv`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneA.LemEstConj

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.X5a
  KineticRiesz.Impl.LaneA.LemEst

variable {d : ℕ}

theorem planeRotation_rot_neg (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) (x : Pos d) :
    planeRotation q hq β (planeRotation q hq (-β) x) = x := by
  simpa using planeRotation_neg_apply q hq (-β) x

theorem phaseRotation_neg_rot (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) (z : Phase d) :
    phaseRotation q hq (-β) (phaseRotation q hq β z) = z :=
  Prod.ext (planeRotation_neg_apply q hq β z.1) (planeRotation_neg_apply q hq β z.2)

theorem phaseRotation_rot_neg (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) (z : Phase d) :
    phaseRotation q hq β (phaseRotation q hq (-β) z) = z :=
  Prod.ext (planeRotation_rot_neg q hq β z.1) (planeRotation_rot_neg q hq β z.2)

/-- Equivariance of the self-interaction `S_i` under the plane rotations. -/
theorem selfForce_rot (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin q → ℕ)
    (β : Fin q → ℝ) (x : Pos d) :
    selfForce s q hq N side (planeRotation q hq β x) =
      planeRotation q hq β (selfForce s q hq N side x) := by
  have key : ∀ α : GridIdx side, rieszForce s (planeRotation q hq β x -
      planeRotation q hq (gridAngle α) (planeRotation q hq β x)) =
      planeRotation q hq β (rieszForce s (x - planeRotation q hq (gridAngle α) x)) := by
    intro α
    have e : planeRotation q hq β x - planeRotation q hq (gridAngle α) (planeRotation q hq β x) =
        planeRotation q hq β (x - planeRotation q hq (gridAngle α) x) := by
      rw [ThClassWithinGrid.rot_comp hq, add_comm (gridAngle α) β, ← ThClassWithinGrid.rot_comp hq]
      exact ((rotLIE q hq β).map_sub x _).symm
    rw [e, ThClassWithinGrid.rieszForce_rot hq]
  simp only [selfForce, key]
  rw [← ThClassWithinGrid.rot_sum hq]
  exact ((rotLIE q hq β).map_smul _ _).symm

/-- The conjugated two-time flow `O_β⁻¹ ∘ Ψ_{i,t,u} ∘ O_β`. -/
noncomputable def conjFlow {n : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (t u : ℝ) (z : Phase d) : Phase d :=
  phaseRotation q hq (-β) (Ψ i t u (phaseRotation q hq β z))

theorem compDens_conj {n : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) {f₀ : Phase d → ℝ}
    (hf₀ : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i : Fin n) (t : ℝ) :
    compDens f₀ (conjFlow q hq β Ψ) i t = fun z => compDens f₀ Ψ i t (phaseRotation q hq β z) := by
  funext z
  simp only [compDens, conjFlow, hf₀]

/-- The `densMeas` field of `g ∘ O_β` is `O_β⁻¹ (F[g] ∘ O_β)`. -/
theorem densField_rot (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) {g : Phase d → ℝ}
    (hg : Measurable g) (x : Pos d) :
    ∫ y, rieszForce s (x - y.1) ∂(densMeas (fun z => g (phaseRotation q hq β z))) =
      planeRotation q hq (-β) (∫ y, rieszForce s (planeRotation q hq β x - y.1) ∂(densMeas g)) := by
  have hgm : Measurable (fun z => g (phaseRotation q hq β z)) :=
    hg.comp (measurePreserving_rotME q hq β).measurable
  rw [integral_densMeas_kernel hgm, integral_densMeas_kernel hg, ← rotLIE_symm_apply]
  refine Eq.trans ?_ ((rotLIE q hq β).symm.toLinearIsometry.integral_comp_comm _)
  rw [← (measurePreserving_rotME q hq β).integral_comp' (fun y' : Phase d =>
    (rotLIE q hq β).symm.toLinearIsometry (max (g y') 0 • rieszForce s (planeRotation q hq β x - y'.1)))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [rotME_apply, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_smul]
  congr 1
  show rieszForce s (x - y.1) =
    (rotLIE q hq β).symm (rieszForce s (planeRotation q hq β x - planeRotation q hq β y.1))
  rw [← rotLIE_apply q hq β x, ← rotLIE_apply q hq β y.1, ← (rotLIE q hq β).map_sub, rotLIE_apply,
    ThClassWithinGrid.rieszForce_rot hq, ← rotLIE_apply, LinearIsometryEquiv.symm_apply_apply]

theorem compField_conj {n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (β : Fin q → ℝ) {f₀ : Phase d → ℝ}
    (hf₀ : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z) (ω : Fin n → ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (u : ℝ) (hm : ∀ j, Measurable (compDens f₀ Ψ j u))
    (x : Pos d) :
    compField s f₀ ω (conjFlow q hq β Ψ) u x =
      planeRotation q hq (-β) (compField s f₀ ω Ψ u (planeRotation q hq β x)) := by
  unfold compField
  rw [← rotLIE_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearIsometryEquiv.map_smul, compDens_conj q hq β hf₀, densField_rot s q hq β (hm j),
    rotLIE_symm_apply]

/-- **LE-9a (I), class step.** The conjugated flow is again a comparison flow. -/
theorem isCompFlow_conj {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    (hf₀ : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z) {ζ : Pos d → ℝ}
    (hζ : ∀ α x, ζ (planeRotation q hq α x) = ζ x) {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (β : Fin q → ℝ) :
    IsCompFlow s q hq f₀ ζ N side Tst (conjFlow q hq β Ψ) := by
  obtain ⟨B, R, hreg⟩ := hΨ.regular
  have hm : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ j, Measurable (compDens f₀ Ψ j u) := fun u hu j =>
    (hreg j u hu).1.continuous.measurable
  have hcd : ∀ i t, compDens f₀ (conjFlow q hq β Ψ) i t = compDens f₀ Ψ i t ∘ phRot q hq β :=
    fun i t => compDens_conj q hq β hf₀ Ψ i t
  refine ⟨fun i t ht => ?_, fun i t ht u hu w hw => ?_, fun i t ht u hu => ?_,
    fun i z t ht u hu => ?_, ⟨B, R, fun i t ht => ?_⟩⟩
  · funext z
    simp only [conjFlow, hΨ.flow_id i t ht, id, phaseRotation_neg_rot]
  · funext z
    simp only [conjFlow, Function.comp_apply, phaseRotation_rot_neg]
    rw [← Function.comp_apply (f := Ψ i u w), hΨ.flow_comp i t ht u hu w hw]
  · exact (phRot q hq (-β)).continuous.comp
      ((hΨ.flow_continuous i t ht u hu).comp (phRot q hq β).continuous)
  · have h := hΨ.flow_ode i (phaseRotation q hq β z) t ht u hu
    have h2 := ((phRot q hq (-β)).toContinuousLinearEquiv : Phase d →L[ℝ] Phase d).hasFDerivAt
      |>.comp_hasDerivWithinAt u h
    refine h2.congr_deriv ?_
    set p := Ψ i t u (phaseRotation q hq β z) with hp
    have hx : (conjFlow q hq β Ψ i t u z).1 = planeRotation q hq (-β) p.1 := rfl
    rw [hx, compField_conj s q hq β hf₀ _ Ψ u (hm u hu), planeRotation_rot_neg, selfForce_rot, hζ]
    refine Prod.ext rfl ?_
    show planeRotation q hq (-β) (ζ p.1 • selfForce s q hq N (side i) p.1 +
        compField s f₀ (gridWeight N side) Ψ u p.1) =
      ζ p.1 • planeRotation q hq (-β) (selfForce s q hq N (side i) p.1) +
        planeRotation q hq (-β) (compField s f₀ (gridWeight N side) Ψ u p.1)
    rw [← rotLIE_apply, LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hreg i t ht
    rw [hcd]
    refine ⟨h1.comp (phRot q hq β).contDiff, fun k hk z => ?_, fun z hz => ?_⟩
    · rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      exact h2 k hk _
    · have := h3 _ hz
      rwa [LinearIsometryEquiv.norm_map] at this

end KineticRiesz.Impl.LaneA.LemEstConj
