module

public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneA.ForceCont
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.EqRange

/-!
# prop:criterion #path (lane B), part 1: the acceleration error `Δ_i` and its measurability

Source l.1051-1052: `L_t(z,z') = K(x-x') - F_t(x)`, `Δ_i = (N-1)⁻¹ ∑_{j≠i} L_t(z_i,z_j)`.
Here `accErr K f T t Z i = (N-1)⁻¹ ∑_{j≠i} K(x_i-x_j) - F_{t'}(x_i)` with `t' = clampT T t ∈ [0,T]`
(the time is clamped so that `pathErr` is a measurable function on all of `ℝ × 𝔻^N`; on `[0,T]`
nothing changes). `pathErr = N⁻¹ ∑_i |accErr_i|` is the `G_N` to which the time-integral
assertion (C6) is applied (l.1062). For `N ≥ 2`, `accErr_i = Δ_i`.
Consumed by: CriterionPathMoment, CriterionPathGronwall, CriterionPath (criterion_path).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- Time clamped to `[0,T]`. -/
@[expose] noncomputable def clampT (T t : ℝ) : ℝ := max 0 (min t T)

theorem continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampT_of_mem {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : clampT T t = t := by
  simp only [clampT, min_eq_left ht.2, max_eq_right ht.1]

/-- `Δ_i` (l.1051): `(N-1)⁻¹ ∑_{j≠i} K(x_i - x_j) - F_t(x_i)`, time clamped to `[0,T]`. -/
@[expose] noncomputable def accErr (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ) {N : ℕ}
    (t : ℝ) (Z : Config d N) (i : Fin N) : Pos d :=
  (pairField (((N : ℝ) - 1)⁻¹) K Z i).2 - vlasovForce K (f (clampT T t)) (Z i).1

/-- `G_N(t, Z) = N⁻¹ ∑_i |Δ_i(t, Z)|` (l.1060-1062). -/
@[expose] noncomputable def pathErr (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ) (N : ℕ)
    (p : ℝ × Config d N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ‖accErr K f T p.1 p.2 i‖

theorem pathErr_nonneg (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ) (N : ℕ)
    (p : ℝ × Config d N) : 0 ≤ pathErr K f T N p :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem measurable_kernel {K : Pos d → Pos d} (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) : Measurable K :=
  measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn

/-- Uniform bound and Lipschitz constant of `F_u` on `[0,T]` (lane A `forceC1`). -/
theorem force_bounds (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ} (hT0 : 0 ≤ T)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) T,
      (∀ x, ‖vlasovForce K (f u) x‖ ≤ C) ∧ LipschitzWith C (vlasovForce K (f u)) := by
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 (T := ⟨T, hT0⟩) hd hKreg hs0 hK
    hrange hw hsol
  refine ⟨C, fun u hu => ⟨fun x => ((hC u hu).2.1 x).1, ?_⟩⟩
  refine lipschitzWith_of_nnnorm_fderiv_le ((hC u hu).1.differentiable one_ne_zero) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact ((hC u hu).2.1 x).2

/-- `(t, x) ↦ F_{clampT T t}(x)` is jointly continuous (lane A: continuity in time, uniform
Lipschitz bound in space). -/
theorem continuous_force (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ} (hT0 : 0 ≤ T)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2) := by
  obtain ⟨C, hC⟩ := force_bounds hd hs0 hKreg hK hrange hw hT0 hsol
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.LaneA.one_add_lt_of_eqRange hrange
    linarith
  have hcont := KineticRiesz.LaneA.weightedCharSol_force_continuousOn hd hKreg hK hsd hw hsol
  have hg : Continuous (fun q : Pos d × ℝ => vlasovForce K (f (clampT T q.2)) q.1) := by
    refine continuous_prod_of_continuous_lipschitzWith _ C (fun x => ?_) (fun t => ?_)
    · exact (hcont x).comp_continuous (continuous_clampT T) (clampT_mem hT0)
    · exact (hC _ (clampT_mem hT0 t)).2
  exact hg.comp continuous_swap

theorem measurable_pathErr (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ} (hT0 : 0 ≤ T)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (N : ℕ) : Measurable (pathErr K f T N) := by
  have hKm := measurable_kernel hKreg
  have hF := (continuous_force hd hs0 hKreg hK hrange hw hT0 hsol).measurable
  have hx : ∀ i : Fin N, Measurable fun p : ℝ × Config d N => (p.2 i).1 := fun i =>
    ((measurable_pi_apply i).comp measurable_snd).fst
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  have h1 : Measurable fun p : ℝ × Config d N => (pairField (((N : ℝ) - 1)⁻¹) K p.2 i).2 := by
    simp only [pairField]
    have hs : Measurable fun p : ℝ × Config d N =>
        ∑ j ∈ Finset.univ.filter (· ≠ i), K ((p.2 i).1 - (p.2 j).1) :=
      Finset.measurable_sum (M := Pos d) _ fun j _ => hKm.comp ((hx i).sub (hx j))
    exact hs.const_smul (((N : ℝ) - 1)⁻¹)
  have h2 : Measurable fun p : ℝ × Config d N => vlasovForce K (f (clampT T p.1)) (p.2 i).1 :=
    hF.comp (measurable_fst.prodMk (hx i))
  exact (h1.sub h2).norm

end KineticRiesz.Impl.LaneE.Criterion
