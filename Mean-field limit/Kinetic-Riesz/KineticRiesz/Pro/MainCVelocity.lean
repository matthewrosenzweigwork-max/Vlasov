module
public import KineticRiesz.Pro.MainCHBound
public import KineticRiesz.Frozen.LaneC.Sec2.PairBVelDeriv

/-! Match the joint phase derivatives against the velocity derivative
of lem:pair, including the second ordering. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

variable {U : ℝ × Phase d × Phase d → ℝ}

noncomputable def velocity (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (p : Phase d × Phase d) :
    Pos d × Pos d →L[ℝ] ℝ :=
  fderiv ℝ (fun v => U (t,withVel p v)) (p.1.2,p.2.2)

theorem velocity_meas (hc : Continuous fun p => U (t,p)) :
    Measurable (velocity U t) := by
  let Ψ := fun (p v : Pos d × Pos d) => U (t,(p.1,v.1),(p.2,v.2))
  have hΨ : Continuous (Function.uncurry Ψ) := hc.comp
    (show Continuous (fun q : (Pos d × Pos d) × Pos d × Pos d =>
      ((q.1.1,q.2.1),(q.1.2,q.2.2))) by fun_prop)
  exact measurable_fderiv_withVel hΨ

theorem velocity_apply {p : Phase d × Phase d}
    (hd : DifferentiableAt ℝ U (t,p)) (v : Pos d × Pos d) :
    velocity U t p v = spatial U t p ((0,v.1),(0,v.2)) := by
  let I := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let J := ContinuousLinearMap.inr ℝ ℝ (Phase d × Phase d)
  let M := J.comp ((I.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).prod
    (I.comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))))
  have he : HasFDerivAt (fun v => (t,withVel p v)) M (p.1.2,p.2.2) := by
    have h := M.hasFDerivAt (x := (p.1.2,p.2.2))
    simpa [M,I,J,withVel,Prod.mk_add_mk,Function.comp_def] using
      h.const_add (t,(p.1.1,(0:Pos d)),(p.2.1,(0:Pos d)))
  have hd' : DifferentiableAt ℝ U (t,withVel p (p.1.2,p.2.2)) := hd
  have h := hd'.hasFDerivAt.comp (p.1.2,p.2.2) he
  exact congrArg (fun l : Pos d × Pos d →L[ℝ] ℝ => l v) h.fderiv

theorem H_velocity_bound (x y z : Phase d)
    (hxy : DifferentiableAt ℝ U (t,x,y)) (hyx : DifferentiableAt ℝ U (t,y,x))
    (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) :
    |H K f U t x y z| ≤
      (‖velocity U t (x,y)‖ + ‖velocity U t (y,x)‖) * ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ := by
  let v := K (x.1-z.1) - vlasovForce K (f t) x.1
  have he : H K f U t x y z = velocity U t (x,y) (v,0) + velocity U t (y,x) (0,v) := by
    rw [velocity_apply hxy,velocity_apply hyx]
    rfl
  rw [he,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v), Real.norm_eq_abs] using
      (velocity U t (x,y)).le_opNorm (v,0)
  · simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v), Real.norm_eq_abs] using
      (velocity U t (y,x)).le_opNorm (0,v)

theorem velocity_pairB :
    velocity (B K χ ψ f a r b lam h c Q) t =
      pairBVelDeriv K χ ψ f a r b lam h (max (t-h) 0) t c (Q t) := rfl

#print axioms H_velocity_bound
#print axioms velocity_pairB
end KineticRiesz.Pro.MainC
