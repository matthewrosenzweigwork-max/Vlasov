module

public import KineticRiesz.Frozen.Shared.Config
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# prop:criterion, #localflow: flattening `𝔻^N ≅ ℝ^{Nd} × ℝ^{Nd}` (volume preserving, linear)

`cfgFlat : Config d N → Phase (N * d)` sends `𝐙` to (all positions, all velocities). It is a
linear, continuous, measure-preserving bijection. Consumer: transport of the truncated `N`-particle
dynamics to the kinetic form `(x, v) ↦ (v, G x)` of `IntFlow.intFlow_measurePreserving`
(volume preservation, l.972).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem measurePreserving_uncurry_pi (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] :
    MeasurePreserving (fun (y : ι → κ → ℝ) (p : ι × κ) => y p.1 p.2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => (volume : Measure ℝ))
      (Measure.pi fun _ : ι × κ => (volume : Measure ℝ)) := by
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (y : ι → κ → ℝ) (p : ι × κ) => y p.1 p.2) ⁻¹' univ.pi s =
      univ.pi fun i => univ.pi fun j => s (i, j) := by
    ext y; simp [Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

theorem measurePreserving_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (e : ι ≃ ι') :
    MeasurePreserving (fun (z : ι → ℝ) (k : ι') => z (e.symm k))
      (Measure.pi fun _ : ι => (volume : Measure ℝ))
      (Measure.pi fun _ : ι' => (volume : Measure ℝ)) := by
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (z : ι → ℝ) (k : ι') => z (e.symm k)) ⁻¹' univ.pi s =
      univ.pi fun i => s (e i) := by
    ext z; simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i; simpa using h (e i)
    · intro h k; simpa using h (e.symm k)
  rw [hpre, Measure.pi_pi]
  exact e.prod_comp (fun k => volume (s k))

/-- Flattening `(Fin N → ℝ^d) → ℝ^{Nd}`. -/
noncomputable def flat (x : Fin N → Pos d) : Pos (N * d) :=
  WithLp.toLp 2 fun k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

noncomputable def unflat (y : Pos (N * d)) : Fin N → Pos d :=
  fun i => WithLp.toLp 2 fun j => y (finProdFinEquiv (i, j))

theorem unflat_flat (x : Fin N → Pos d) : unflat (flat x) = x := by
  funext i; ext j
  simp only [flat, unflat, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

theorem flat_unflat (y : Pos (N * d)) : flat (unflat y) = y := by
  ext k
  simp only [flat, unflat, WithLp.ofLp_toLp, Prod.mk.eta, Equiv.apply_symm_apply]

noncomputable def flatL : (Fin N → Pos d) →ₗ[ℝ] Pos (N * d) where
  toFun := flat
  map_add' x y := by ext k; simp [flat]
  map_smul' c x := by ext k; simp [flat]

noncomputable def unflatL : Pos (N * d) →ₗ[ℝ] (Fin N → Pos d) where
  toFun := unflat
  map_add' x y := by funext i; ext j; simp [unflat]
  map_smul' c x := by funext i; ext j; simp [unflat]

theorem continuous_flat : Continuous (flat : (Fin N → Pos d) → Pos (N * d)) :=
  LinearMap.continuous_of_finiteDimensional flatL

theorem continuous_unflat : Continuous (unflat : Pos (N * d) → Fin N → Pos d) :=
  LinearMap.continuous_of_finiteDimensional unflatL

theorem measurePreserving_flat :
    MeasurePreserving (flat : (Fin N → Pos d) → Pos (N * d)) := by
  have h1 : MeasurePreserving (fun (x : Fin N → Pos d) (i : Fin N) => WithLp.ofLp (x i))
      volume (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    measurePreserving_pi (fun _ => volume) (fun _ => _) (fun _ => PiLp.volume_preserving_ofLp _)
  have h2 := measurePreserving_uncurry_pi (Fin N) (Fin d)
  have h3 := measurePreserving_reindex (finProdFinEquiv (m := N) (n := d))
  have h4 : MeasurePreserving (WithLp.toLp 2 : (Fin (N * d) → ℝ) → Pos (N * d))
      (Measure.pi fun _ => volume) volume := PiLp.volume_preserving_toLp _
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext x; rfl

/-- Positions and velocities of `𝐙`, flattened. -/
noncomputable def cfgFlat (Z : Config d N) : Phase (N * d) :=
  (flat fun i => (Z i).1, flat fun i => (Z i).2)

noncomputable def cfgUnflat (p : Phase (N * d)) : Config d N :=
  fun i => (unflat p.1 i, unflat p.2 i)

theorem cfgUnflat_cfgFlat (Z : Config d N) : cfgUnflat (cfgFlat Z) = Z := by
  funext i; simp [cfgFlat, cfgUnflat, unflat_flat]

theorem cfgFlat_cfgUnflat (p : Phase (N * d)) : cfgFlat (cfgUnflat p) = p := by
  have h1 : (fun i => (cfgUnflat (N := N) p i).1) = unflat p.1 := rfl
  have h2 : (fun i => (cfgUnflat (N := N) p i).2) = unflat p.2 := rfl
  simp only [cfgFlat, h1, h2, flat_unflat]

theorem continuous_cfgFlat : Continuous (cfgFlat : Config d N → Phase (N * d)) :=
  (continuous_flat.comp (continuous_pi fun i => (continuous_apply i).fst)).prodMk
    (continuous_flat.comp (continuous_pi fun i => (continuous_apply i).snd))

theorem continuous_cfgUnflat : Continuous (cfgUnflat : Phase (N * d) → Config d N) :=
  continuous_pi fun i => ((continuous_apply i).comp (continuous_unflat.comp continuous_fst)).prodMk
    ((continuous_apply i).comp (continuous_unflat.comp continuous_snd))

theorem measurePreserving_cfgFlat :
    MeasurePreserving (cfgFlat : Config d N → Phase (N * d)) := by
  have h1 := volume_measurePreserving_arrowProdEquivProdArrow (Pos d) (Pos d) (Fin N)
  have h2 := (measurePreserving_flat (d := d) (N := N)).prod (measurePreserving_flat (d := d) (N := N))
  have := h2.comp h1
  convert this using 1
  funext Z; rfl

/-- The flattening as a measurable equivalence. -/
noncomputable def cfgFlatE : Config d N ≃ᵐ Phase (N * d) where
  toFun := cfgFlat
  invFun := cfgUnflat
  left_inv := cfgUnflat_cfgFlat
  right_inv := cfgFlat_cfgUnflat
  measurable_toFun := continuous_cfgFlat.measurable
  measurable_invFun := continuous_cfgUnflat.measurable

theorem measurePreserving_cfgUnflat :
    MeasurePreserving (cfgUnflat : Phase (N * d) → Config d N) := by
  have := MeasurePreserving.symm (cfgFlatE (d := d) (N := N)) (μa := volume) (μb := volume)
    measurePreserving_cfgFlat
  exact this

end KineticRiesz.Impl.LaneE.Criterion
