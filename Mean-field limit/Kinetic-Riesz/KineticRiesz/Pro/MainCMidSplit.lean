module
public import KineticRiesz.Pro.MainPSplit
public import KineticRiesz.Pro.MainPVariation

/-! Differentiation of a triangular window whose integrand vanishes at
the upper endpoint. Domains of both derivatives are the actual window. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

theorem split_window
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (ht : t ∈ Ioo (0:ℝ) T) (hh : 0 < h) (hN : 2 ≤ N) {z : Config d N}
    {B : ℝ × Config d N → ℝ} (hB : DifferentiableAt ℝ B (t,z))
    {G : ℝ → ℝ × Config d N → ℝ} (hG : Family G)
    (he : ∀ x ∈ Icc (0:ℝ) T, ∀ y : Config d N,
      B (x,fun k => flowAt Zf x t (y k)) = window (fun u => G u (x,y)) h x)
    (hz : G t (t,z) = 0)
    {D D' : ℝ → ℝ} (hc : Continuous D)
    (hD : ∀ u ∈ Icc (0:ℝ) T, HasDerivAt (fun x => G u (x,z)) (D u) t)
    (hD' : ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
      HasDerivAt (fun x : ℝ => G u (t,z+(x-1) • stepV (DeltaK K (f t) z))) (D' u) 1) :
    IntervalIntegrable (fun u => (1-(t-u)/h)*(D u + D' u)) volume (max (t-h) 0) t ∧
    material K B t z = -(h⁻¹ * (∫ u in max (t-h) 0..t, G u (t,z))) +
      window (fun u => D u + D' u) h t := by
  have hg (x : ℝ) : Continuous (fun u => G u (x,z)) := hG.left_cont (x,z)
  obtain ⟨L,hL⟩ := hG.lip _ (isCompact_Icc (a := (0:ℝ)) (b := T)) _
    (isCompact_Icc.prod (isCompact_singleton (x := z)) :
      IsCompact (Icc (0:ℝ) T ×ˢ {z}))
  have ht' := Ioo_subset_Icc_self ht
  have hl (u) (hu : u ∈ Icc (0:ℝ) T) (x) (hx : x ∈ Icc (0:ℝ) T) :
      |G u (x,z) - G u (t,z)| ≤ (L:ℝ) * |x-t| := by
    simpa only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (x-t)),Real.dist_eq] using
      (hL u hu).dist_le_mul (x,z) ⟨hx,rfl⟩ (t,z) ⟨ht',rfl⟩
  have hm := slope_window (D := D) hg hh hl ht
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hD u
      ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht'.2⟩)
  have hw := (hm.hasDerivWithinAt (s := Iic t)).add (window_left (hg t) hh t)
  rw [hz,zero_sub] at hw

  have hw' : HasDerivWithinAt (fun x => B (x,fun k => flowAt Zf x t (z k)))
      (window D h t + -(h⁻¹ * (∫ u in max (t-h) 0..t, G u (t,z))))
      (Icc 0 t) t := by
    refine (hw.mono Icc_subset_Iic_self).congr ?_ ?_
    · intro x hx
      rw [he x ⟨hx.1,hx.2.trans ht'.2⟩]
      exact (sub_add_cancel _ _).symm
    · rw [he t ht']
      exact (sub_add_cancel _ _).symm
  have hf : Family fun u => fun y : Config d N => G u (t,y) :=
    hG.comp (Family.ofLocal (show ContDiff ℝ 1 (fun y : Config d N => (t,y)) by fun_prop).locallyLipschitz)
  obtain ⟨hi',hd'⟩ := line_window (D := D') (z:=z) (v:=stepV (DeltaK K (f t) z)) hf hh ht'.1 hD'
  have hd : HasDerivAt (fun x : ℝ => B (t,z+(x-1) • stepV (DeltaK K (f t) z)))
      (window D' h t) 1 := by
    refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simpa only [flowAt_self hZ] using he t ht' (z+(x-1) • stepV (DeltaK K (f t) z))
  have hi : IntervalIntegrable (fun u => (1-(t-u)/h)*D u) volume (max (t-h) 0) t :=
    ((show Continuous fun u => 1-(t-u)/h by fun_prop).mul hc).intervalIntegrable _ _
  rw [material_split hZ ht hN hB hw' hd,add_comm (window D h t),add_assoc]
  simp only [window,mul_add]
  exact ⟨hi.add hi',congrArg (_ + ·) (intervalIntegral.integral_add hi hi').symm⟩

#print axioms split_window
end Mid
end KineticRiesz.Pro.MainC
