module

public import KineticRiesz.Impl.LaneA.LocalSupport

/-!
# A, L8 (lem:local uniqueness): parts independent of the L3 estimate

- `deriv_along`: Duhamel derivative. Let `f` be transported by `E` and let `γ` be an integral curve of
  another field `E₁`. Then `d/du f(u, γ u) = Df_u(γ u) (E₁ - E)(u, γ u)` within `[a, b]`.
- `transport_unique`: two smooth solutions of the same linear transport equation that agree at
  time `0` agree on `[a, b]`, provided the characteristics reach every point.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalFlow

section Core

variable {d : ℕ}

/-- Duhamel derivative along a characteristic of another field. -/
theorem deriv_along {a b : ℝ} (hab : a < b) {f : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    {E : ℝ → Phase d → Phase d}
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    {E₁ : ℝ → Phase d → Phase d} {γ : ℝ → Phase d} (hγ : ∀ u, HasDerivAt γ (E₁ u (γ u)) u) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => f u (γ u))
      (fderiv ℝ (f u) (γ u) (E₁ u (γ u) - E u (γ u))) (Icc a b) u := by
  intro u hu
  have hdiff : DifferentiableWithinAt ℝ (Function.uncurry f) (Icc a b ×ˢ univ) (u, γ u) :=
    (hf.differentiableOn (by simp)) _ ⟨hu, mem_univ _⟩
  set D := fderivWithin ℝ (Function.uncurry f) (Icc a b ×ˢ univ) (u, γ u)
  have hD : HasFDerivWithinAt (Function.uncurry f) D (Icc a b ×ˢ univ) (u, γ u) :=
    hdiff.hasFDerivWithinAt
  have ht : HasDerivWithinAt (fun u' => f u' (γ u)) (D (1, 0)) (Icc a b) u := by
    have hc : HasDerivWithinAt (fun u' : ℝ => (u', γ u)) ((1 : ℝ), (0 : Phase d)) (Icc a b) u :=
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (γ u))).hasDerivWithinAt
    exact hD.comp_hasDerivWithinAt u hc
      (fun u' hu' => (show (u', γ u) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu', mem_univ _⟩))
  have ht' : D (1, 0) = -(fderiv ℝ (f u) (γ u) (E u (γ u))) :=
    (uniqueDiffOn_Icc hab u hu).eq_deriv _ ht (heq u hu (γ u))
  have hx : HasFDerivAt (f u) (D.comp ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)))
      (γ u) := by
    have hc : HasFDerivAt (fun z' : Phase d => (u, z'))
        ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) (γ u) :=
      (hasFDerivAt_const u (γ u)).prodMk (hasFDerivAt_id (γ u))
    have := hD.comp (γ u) (hc.hasFDerivWithinAt (s := univ))
      (fun z' _ => (show (u, z') ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu, mem_univ z'⟩))
    exact hasFDerivWithinAt_univ.1 this
  have hx' : fderiv ℝ (f u) (γ u) =
      D.comp ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) := hx.fderiv
  have hcurve : HasDerivAt (fun u' => (u', γ u')) ((1 : ℝ), E₁ u (γ u)) u :=
    (hasDerivAt_id u).prodMk (hγ u)
  have hall := hD.comp_hasDerivWithinAt u hcurve.hasDerivWithinAt
    (fun u' hu' => (show (u', γ u') ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu', mem_univ _⟩))
  have hval : D ((1 : ℝ), E₁ u (γ u)) = fderiv ℝ (f u) (γ u) (E₁ u (γ u) - E u (γ u)) := by
    have e : ((1 : ℝ), E₁ u (γ u)) = ((1 : ℝ), (0 : Phase d)) + ((0 : ℝ), E₁ u (γ u)) := by simp
    have e2 : ∀ h : Phase d, D ((0 : ℝ), h) = fderiv ℝ (f u) (γ u) h := fun h => by
      rw [hx']; simp
    rw [e, map_add, ht', e2, map_sub]
    abel
  rw [← hval]
  exact hall

/-- Transport uniqueness: same field, same data at time `0`, characteristics through every point. -/
theorem transport_unique {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b) {f f' : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    {E : ℝ → Phase d → Phase d}
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z) (-(fderiv ℝ (f' t) z (E t z)))
      (Icc a b) t)
    {Y : ℝ → Phase d → Phase d} (hY : ∀ w u, HasDerivAt (fun u => Y u w) (E u (Y u w)) u)
    (hsurj : ∀ t z, ∃ w, Y t w = z) (hinit : f 0 = f' 0) : ∀ t ∈ Icc a b, f t = f' t := by
  intro t ht
  funext z
  obtain ⟨w, rfl⟩ := hsurj t z
  have c1 := const_along hab hf heq (γ := fun u => Y u w) (hY w)
  have c2 := const_along hab hf' heq' (γ := fun u => Y u w) (hY w)
  have e1 : f t (Y t w) = f 0 (Y 0 w) := (c1 t ht).trans (c1 0 h0).symm
  have e2 : f' t (Y t w) = f' 0 (Y 0 w) := (c2 t ht).trans (c2 0 h0).symm
  rw [e1, e2, hinit]

end Core

end KineticRiesz.LaneA.LocalUniq
