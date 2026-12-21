module
public import KineticRiesz.Pro.MainCH
public import KineticRiesz.Pro.MainCBSpatial

/-! Vanishing of the two label means needed in eq:third. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

theorem H_last_zero (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (U : ℝ × Phase d × Phase d → ℝ) (x y : Phase d) :
    Integrable (H K f U t x y) (densMeas (f t)) ∧
    ∫ z, H K f U t x y z ∂densMeas (f t) = 0 := by
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let I : Pos d →L[ℝ] Phase d := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let J := ContinuousLinearMap.inr ℝ ℝ (Phase d × Phase d)
  let A := ContinuousLinearMap.inl ℝ (Phase d) (Phase d)
  let B := ContinuousLinearMap.inr ℝ (Phase d) (Phase d)
  let L := ((fderiv ℝ U (t,x,y)).comp (J.comp (A.comp I))) +
    ((fderiv ℝ U (t,y,x)).comp (J.comp (B.comp I)))
  let D := fun z : Phase d => K (x.1-z.1) - vlasovForce K (f t) x.1
  obtain ⟨h1,h2⟩ := kernel_integral_densMeas hsol ht x.1
  have hI : Integrable D (densMeas (f t)) := h1.sub (integrable_const _)
  have h0 : ∫ z, D z ∂densMeas (f t) = 0 := by
    unfold D
    rw [integral_sub h1 (integrable_const _), h2, integral_const]
    simp
  have hL : H K f U t x y = fun z => L (D z) := rfl
  rw [hL]
  exact ⟨L.integrable_comp hI, by rw [L.integral_comp_comm hI,h0,map_zero]⟩

theorem H_middle_zero {t : ℝ} {ν : ℝ → Measure (Phase d)} [IsProbabilityMeasure (ν t)]
    (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (hd : ∀ᵐ p ∂(ν t).prod (ν t), ∀ v w : Phase d,
      Integrable (fun x => spatial U t (x,p.2) (0,w)) (ν t) ∧
      Integrable (fun y => spatial U t (p.1,y) (v,0)) (ν t) ∧
      spatial (project ν U) t p (v,w) =
        spatial U t p (v,w) -
          (∫ x, spatial U t (x,p.2) (0,w) ∂ν t) -
          (∫ y, spatial U t (p.1,y) (v,0) ∂ν t)) :
    ∀ᵐ p ∂(ν t).prod (ν t), ∫ y, H K f (project ν U) t p.1 y p.2 ∂ν t = 0 := by
  have hswap := ae_swap_of_ae hd
  have hrows := Measure.ae_ae_of_ae_prod (hd.and hswap)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrows] with p hp
  let v := kick K (f t) p.1 p.2
  let A := fun y => spatial U t (p.1,y) (v,0)
  let B := fun y => spatial U t (y,p.1) (0,v)
  obtain ⟨y,hy⟩ := hp.exists
  have hA : Integrable A (ν t) := (hy.1 v 0).2.1
  have hB : Integrable B (ν t) := (hy.2 0 v).1
  have he : (fun y => H K f (project ν U) t p.1 y p.2) =ᵐ[ν t]
      fun y => (A y - ∫ w, A w ∂ν t) + (B y - ∫ w, B w ∂ν t) := by
    filter_upwards [hp] with y hy
    change spatial (project ν U) t (p.1,y) (v,0) +
      spatial (project ν U) t (y,p.1) (0,v) = _
    have e0 (q) : spatial U t q (0,0) = 0 := by
      exact map_zero (fderiv ℝ U (t,q))
    have e2 : spatial (project ν U) t (y,p.1) (0,v) = _ := (hy.2 0 v).2.2
    rw [(hy.1 v 0).2.2,e2]
    simp only [A,B,Prod.swap_prod_mk,e0,integral_zero,sub_zero]
  have hA' : Integrable (fun y => A y - ∫ w, A w ∂ν t) (ν t) := hA.sub (integrable_const _)
  have hB' : Integrable (fun y => B y - ∫ w, B w ∂ν t) (ν t) := hB.sub (integrable_const _)
  rw [integral_congr_ae he, integral_add hA' hB',
    integral_sub hA (integrable_const _),integral_sub hB (integrable_const _)]
  simp

#print axioms H_last_zero
#print axioms H_middle_zero
end KineticRiesz.Pro.MainC
