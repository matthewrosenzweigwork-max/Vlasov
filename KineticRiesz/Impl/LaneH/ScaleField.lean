module

public import KineticRiesz.Impl.LaneH.ExtField

/-!
# G4: physical to scaled variables (l.7735-7736, "the force due to each component has coefficient
`ℓ ℓ^{-1-s}/L = 1`")

* `scaleX ℓ f (x, v) = ℓ^{-d} f(x/ℓ, v)`, the spatial dilation that preserves mass.
* `rieszFieldSmooth_scaleX`: `F[scaleX ℓ f](x) = ℓ^{-(s+1)} F[f](x/ℓ)` for `s ≠ 0`, `ℓ > 0` and a
  differentiable spatial density. The proof uses homogeneity of `g_s` and the substitution `y = ℓ y'`.
* `scaledComponent_eq_scaleX`: the physical moving-frame component is the dilation of its scaled frame
  translate `shiftPhase (G u) (c/ℓ + u p) p`, `u = t/ℓ`.
* `field_scaledComponent_coeff_one`: with weight `1/L` and `L ℓ^s = 1`, the scaled-variable force
  `ℓ · (1/L) F[component](ℓ y)` equals the field of the scaled frame component at `y`, with coefficient
  exactly one. `natCast_mul_rpow_rpow_neg_inv`: `L (L^{-1/s})^s = 1`.

Nothing here assumes any [A-sol] result.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology

/-- mass-preserving spatial dilation: `ℓ^{-d} f(x/ℓ, v)` -/
@[expose] noncomputable def scaleX {d : ℕ} (ℓ : ℝ) (f : Phase d → ℝ) (z : Phase d) : ℝ :=
  ℓ ^ (-(d : ℝ)) * f (ℓ⁻¹ • z.1, z.2)

theorem rieszPotential_smul {d : ℕ} {s : ℝ} (hs : s ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Pos d) :
    rieszPotential s (ℓ • y) = ℓ ^ (-s) * rieszPotential s y := by
  unfold rieszPotential
  simp only [hs, ↓reduceIte]
  rw [norm_smul, Real.norm_of_nonneg hℓ.le, Real.mul_rpow hℓ.le (norm_nonneg _)]
  ring

theorem spatialDensity_scaleX {d : ℕ} (ℓ : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    spatialDensity (scaleX ℓ f) x = ℓ ^ (-(d : ℝ)) * spatialDensity f (ℓ⁻¹ • x) := by
  simp only [spatialDensity, scaleX]
  exact integral_const_mul _ _

theorem gradient_spatialDensity_scaleX {d : ℕ} {ℓ : ℝ} {f : Phase d → ℝ}
    (hρ : Differentiable ℝ (spatialDensity f)) (z : Pos d) :
    gradient (spatialDensity (scaleX ℓ f)) z =
      (ℓ ^ (-(d : ℝ)) * ℓ⁻¹) • gradient (spatialDensity f) (ℓ⁻¹ • z) := by
  have hfun : spatialDensity (scaleX ℓ f) = fun z => ℓ ^ (-(d : ℝ)) * spatialDensity f (ℓ⁻¹ • z) :=
    funext (spatialDensity_scaleX ℓ f)
  rw [hfun]
  refine HasGradientAt.gradient ?_
  have h1 : HasFDerivAt (fun z : Pos d => ℓ⁻¹ • z) (ℓ⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) z :=
    (hasFDerivAt_id z).const_smul ℓ⁻¹
  have h2 : HasFDerivAt (fun z : Pos d => ℓ ^ (-(d : ℝ)) * spatialDensity f (ℓ⁻¹ • z)) _ z :=
    ((hρ (ℓ⁻¹ • z)).hasFDerivAt.comp z h1).const_mul (ℓ ^ (-(d : ℝ)))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h2 using 1
  rw [map_smul, gradient, LinearIsometryEquiv.apply_symm_apply]
  ext v
  change (ℓ ^ (-(d : ℝ)) * ℓ⁻¹) * fderiv ℝ (spatialDensity f) (ℓ⁻¹ • z) v =
    ℓ ^ (-(d : ℝ)) * fderiv ℝ (spatialDensity f) (ℓ⁻¹ • z) (ℓ⁻¹ • v)
  rw [map_smul, smul_eq_mul]
  ring

/-- dilation law of the field (`s ≠ 0`): `F[scaleX ℓ f](x) = ℓ^{-(s+1)} F[f](x/ℓ)` -/
theorem rieszFieldSmooth_scaleX {d : ℕ} {s : ℝ} (hs : s ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {f : Phase d → ℝ} (hρ : Differentiable ℝ (spatialDensity f)) (x : Pos d) :
    rieszFieldSmooth s (scaleX ℓ f) x = ℓ ^ (-(s + 1)) • rieszFieldSmooth s f (ℓ⁻¹ • x) := by
  unfold rieszFieldSmooth
  simp_rw [gradient_spatialDensity_scaleX hρ]
  set c : ℝ := ℓ ^ (-(d : ℝ)) * ℓ⁻¹ with hcdef
  set F : Pos d → Pos d := fun y =>
    rieszPotential s y • (c • gradient (spatialDensity f) (ℓ⁻¹ • (x - y))) with hFdef
  have hsub := Measure.integral_comp_smul (μ := (volume : Measure (Pos d))) F ℓ
  rw [finrank_euclideanSpace_fin] at hsub
  have hpos : 0 < ℓ ^ d := pow_pos hℓ d
  have hint : ∫ y, F y = ℓ ^ d • ∫ y, F (ℓ • y) := by
    rw [hsub, smul_smul, abs_of_pos (inv_pos.2 hpos), mul_inv_cancel₀ hpos.ne', one_smul]
  have hpt : ∀ y : Pos d, F (ℓ • y) =
      (ℓ ^ (-s) * c) • (rieszPotential s y • gradient (spatialDensity f) (ℓ⁻¹ • x - y)) := by
    intro y
    have hxy : ℓ⁻¹ • (x - ℓ • y) = ℓ⁻¹ • x - y := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
    simp only [hFdef, hxy, rieszPotential_smul hs hℓ, smul_smul]
    congr 1
    ring
  show -∫ y, F y = _
  have hk : ℓ ^ d * (ℓ ^ (-s) * c) = ℓ ^ (-(s + 1)) := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hℓ, ← Real.rpow_add hℓ,
      ← Real.rpow_add hℓ]
    congr 1
    ring
  rw [hint, integral_congr_ae (Eventually.of_forall hpt), integral_smul, smul_smul, hk, smul_neg]

/-- the physical moving-frame component is the dilation of its scaled frame translate -/
theorem scaledComponent_eq_scaleX {d : ℕ} (G : ℝ → Phase d → ℝ) (ℓ : ℝ) (q : Pos d × Pos d)
    (t : ℝ) :
    scaledComponent G ℓ q t =
      scaleX ℓ (shiftPhase (G (t / ℓ)) (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) q.2) := by
  funext z
  obtain ⟨x, v⟩ := z
  rw [scaledComponent_eq_shiftPhase]
  rfl

theorem natCast_mul_rpow_rpow_neg_inv {L : ℕ} (hL : 0 < L) {s : ℝ} (hs : s ≠ 0) :
    (L : ℝ) * ((L : ℝ) ^ (-1 / s)) ^ s = 1 := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.rpow_mul hLp.le, show -1 / s * s = (-1 : ℝ) by field_simp, Real.rpow_neg_one,
    mul_inv_cancel₀ hLp.ne']

/-- coefficient one (l.7735-7736): with weight `1/L` and `L ℓ^s = 1`, the scaled-variable force
`ℓ · (1/L) F[component j](ℓ y)` is the field of the scaled frame component at `y` -/
theorem field_scaledComponent_coeff_one {d L : ℕ} {s : ℝ} (hs : s ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hLℓ : (L : ℝ) * ℓ ^ s = 1) (G : ℝ → Phase d → ℝ) (q : Pos d × Pos d) (t : ℝ)
    (hρ : Differentiable ℝ (spatialDensity (G (t / ℓ)))) (y : Pos d) :
    ℓ • ((1 / (L : ℝ)) • rieszFieldSmooth s (scaledComponent G ℓ q t) (ℓ • y)) =
      rieszFieldSmooth s (shiftPhase (G (t / ℓ)) (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) q.2) y := by
  have hρ' : Differentiable ℝ
      (spatialDensity (shiftPhase (G (t / ℓ)) (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) q.2)) := by
    have h : spatialDensity (shiftPhase (G (t / ℓ)) (ℓ⁻¹ • q.1 + (t / ℓ) • q.2) q.2) =
        fun x => spatialDensity (G (t / ℓ)) (x - (ℓ⁻¹ • q.1 + (t / ℓ) • q.2)) :=
      funext fun x => spatialDensity_shiftPhase _ _ _ x
    rw [h]
    exact hρ.comp (differentiable_id.sub_const _)
  rw [scaledComponent_eq_scaleX, rieszFieldSmooth_scaleX hs hℓ hρ', inv_smul_smul₀ hℓ.ne',
    smul_smul, smul_smul]
  have hL0 : (L : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hLℓ; exact zero_ne_one hLℓ
  have hcoef : ℓ * (1 / (L : ℝ)) * ℓ ^ (-(s + 1)) = 1 := by
    have h1 : ℓ ^ (-(s + 1)) = (ℓ ^ s)⁻¹ * ℓ⁻¹ := by
      rw [← Real.rpow_neg hℓ.le, ← Real.rpow_neg_one, ← Real.rpow_add hℓ]
      congr 1; ring
    have h2 : ℓ ^ s = (L : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hLℓ
    rw [h1, h2, inv_inv]
    field_simp
  rw [hcoef, one_smul]

end KineticRiesz.Impl.LaneH
