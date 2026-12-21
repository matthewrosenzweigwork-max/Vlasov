module

public import KineticRiesz.Impl.LaneE.CriterionFlow
public import KineticRiesz.Frozen.Shared.newtonField

/-! A complete, autonomous flow on configuration space. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

structure GlobalFlow (V : Config d N → Config d N) where
  X : ℝ → Config d N → Config d N
  zero : ∀ z, X 0 z = z
  add : ∀ s t z, X (s+t) z = X s (X t z)
  deriv : ∀ z t, HasDerivAt (fun u => X u z) (V (X t z)) t
  c1 : ContDiff ℝ 1 (fun p : ℝ × Config d N => X p.1 p.2)
  mp : ∀ t, MeasurePreserving (X t) volume volume

namespace GlobalFlow
variable {V : Config d N → Config d N} (X : GlobalFlow V)

theorem inverse (t : ℝ) (z : Config d N) : X.X (-t) (X.X t z) = z := by
  rw [← X.add, neg_add_cancel, X.zero]

theorem inverse' (t : ℝ) (z : Config d N) : X.X t (X.X (-t) z) = z := by
  rw [← X.add, add_neg_cancel, X.zero]

theorem continuous : Continuous (fun p : ℝ × Config d N => X.X p.1 p.2) := X.c1.continuous

theorem cont (t : ℝ) : Continuous (X.X t) :=
  X.continuous.comp (continuous_const.prodMk continuous_id)

def test (ψ : Config d N → ℝ) (p : ℝ × Config d N) : ℝ := ψ (X.X (-p.1) p.2)

variable {ψ : Config d N → ℝ}

theorem test_c1 (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (X.test ψ) :=
  hψ.comp (X.c1.comp (contDiff_fst.neg.prodMk contDiff_snd))

theorem test_const (ψ : Config d N → ℝ) (z : Config d N) (t : ℝ) :
    X.test ψ (t, X.X t z) = ψ z := by simp [test, X.inverse]

theorem test_eq (hψ : ContDiff ℝ 1 ψ) (p : ℝ × Config d N) :
    fderiv ℝ (X.test ψ) p (1, V p.2) = 0 := by
  obtain ⟨t,y⟩ := p
  let z := X.X (-t) y
  have ht : X.X t z = y := X.inverse' t y
  have hcurve : HasDerivAt (fun u => (u, X.X u z)) (1, V (X.X t z)) t :=
    (hasDerivAt_id' t).prodMk (X.deriv z t)
  have hd := (((X.test_c1 hψ).differentiable one_ne_zero (t, X.X t z)).hasFDerivAt).comp_hasDerivAt
    t hcurve
  have heq : X.test ψ ∘ (fun u => (u, X.X u z)) = fun _ => ψ z := funext (X.test_const ψ z)
  rw [heq, ht] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem test_support (ψ : Config d N → ℝ) {p : ℝ × Config d N} (hp : p ∈ tsupport (X.test ψ)) :
    X.X (-p.1) p.2 ∈ tsupport ψ := by
  let g := fun p : ℝ × Config d N => X.X (-p.1) p.2
  have hg : Continuous g := X.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have hs : Function.support (X.test ψ) ⊆ g ⁻¹' tsupport ψ :=
    fun _ h => subset_tsupport ψ h
  exact (closure_minimal hs ((isClosed_tsupport ψ).preimage hg)) hp

theorem test_compact (hψ : HasCompactSupport ψ) {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (tsupport (X.test ψ) ∩ (S ×ˢ univ)) := by
  have hc := (hS.prod hψ.isCompact).image (continuous_fst.prodMk X.continuous)
  refine hc.of_isClosed_subset ((isClosed_tsupport _).inter
    (hS.isClosed.prod isClosed_univ)) ?_
  rintro ⟨t,y⟩ ⟨hp,ht⟩
  exact ⟨(t, X.X (-t) y), ⟨ht.1, X.test_support ψ hp⟩, Prod.ext rfl (X.inverse' t y)⟩

end GlobalFlow
#print axioms GlobalFlow.test_eq
#print axioms GlobalFlow.test_compact
end KineticRiesz.Pro.DJ
