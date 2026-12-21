module
public import KineticRiesz.Pro.ClassChain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KineticRiesz.Frozen.LaneF.GradL

/-! A moving triangular average along a curve pulled to a fixed time. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}

theorem moving_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} (hF : Continuous F) {τ : ℝ} (hτ : 0 < τ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {X : ℝ → E} {w : E}
    (hX : HasDerivWithinAt X w (Icc (0:ℝ) T) t) {L : E →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun x => ∫ v in (0 : ℝ)..τ, (1-v/τ)*F (t+v,x)) L (X t)) :
    HasDerivWithinAt (fun r => ∫ v in (0 : ℝ)..τ, (1-v/τ)*F (r+v,X r))
      (τ⁻¹ * (∫ v in (0 : ℝ)..τ, F (t+v,X t)) - F (t,X t) + L w) (Icc (0:ℝ) T) t := by
  let A := fun x u => ∫ v in (0 : ℝ)..τ, (1-v/τ)*F (u+v,x)
  let D := fun z : ℝ × E => τ⁻¹ * (∫ v in (0 : ℝ)..τ, F (z.1+v,z.2)) - F z
  have hD : Continuous D := by
    apply Continuous.sub _ hF
    apply Continuous.const_mul
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 τ
    exact hF.comp (by fun_prop : Continuous (fun z : (ℝ × E) × ℝ => (z.1.1+z.2,z.1.2)))
  have hA (x) (u) : HasDerivWithinAt (A x) (D (u,x)) (Icc (0:ℝ) T) u :=
    (triangular_derivative (F := fun s => F (s,x))
      (hF.comp (continuous_id.prodMk continuous_const)) hτ u).hasDerivWithinAt
  let G := fun r u => A (X r) u - A (X t) u
  let B := fun r u => D (u,X r) - D (u,X t)
  have hB : ContinuousWithinAt (Function.uncurry B) (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) (t,t) := by
    have hz : ContinuousWithinAt (fun p : ℝ × ℝ => X p.1)
        (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) (t,t) :=
      hX.continuousWithinAt.comp continuousWithinAt_fst (fun _ hp => hp.1)
    exact (hD.continuousAt.comp_continuousWithinAt (continuousWithinAt_snd.prodMk hz)).sub
      (hD.continuousAt.comp_continuousWithinAt (continuousWithinAt_snd.prodMk continuousWithinAt_const))
  have hZ := moving_zero ht (F := G) (B := B)
    (fun r _ u _ => (hA (X r) u).sub (hA (X t) u)) hB (sub_self _)
  have hY : HasDerivWithinAt (fun r => A (X r) t) (L w) (Icc (0:ℝ) T) t :=
    hL.comp_hasDerivWithinAt t hX
  have hh := ((((hA (X t) t).add hY).add hZ).sub_const (A (X t) t))
  rw [add_zero] at hh
  have he (r : ℝ) : A (X r) r = A (X t) r + A (X r) t + (G r r - G r t) - A (X t) t := by
    unfold G; ring
  exact hh.congr (fun r _ => he r) (he t)

theorem traj_clamp_joint (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) Tst) :
    Continuous (fun x : ℝ × Phase d => Ψ i t (clampT Tst x.1) x.2) := by
  obtain ⟨K,hK,hL⟩ := flow_dist_bound hd hs hsd hb hζ hΨ
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let g := fun x : ℝ × Phase d => Ψ i t (clampT Tst x.1) z.2
  have hg : Continuous g := (traj_clamp_cont hΨ i ht z.2).comp continuous_fst
  have hc : Continuous (fun x : ℝ × Phase d => K * ‖x.2-z.2‖ + ‖g x - g z‖) := by fun_prop
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hh := hc.tendsto z
  simp only [sub_self,norm_zero,mul_zero,add_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g p) _).trans
    (add_le_add (hL i _ ht _ (clampT_mem (ht.1.trans ht.2) p.1) p.2 z.2) le_rfl)

theorem pair_gradient {U : Phase d × Phase d → ℝ} {x y : Phase d}
    (hU : DifferentiableAt ℝ U (x,y)) (w w' : Pos d) :
    fderiv ℝ U (x,y) ((0,w),(0,w')) =
      fderiv ℝ (fun v => U ((x.1,v),y)) x.2 w +
      fderiv ℝ (fun v => U (x,(y.1,v))) y.2 w' := by
  have hx := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y).comp x.2 (f := fun v => (x.1,v)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)
  have hy := (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y).comp y.2 (f := fun v => (y.1,v)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
  have hx' := hU.hasFDerivAt.comp x.2 (f := fun v => ((x.1,v),y)) hx
  have hy' := hU.hasFDerivAt.comp y.2 (f := fun v => (x,(y.1,v))) hy
  simp only [Function.comp_def] at hx' hy'
  rw [hx'.fderiv,hy'.fderiv]
  rw [show (((0,w),(0,w')) : Phase d × Phase d) = ((0,w),0) + (0,(0,w')) by simp, map_add]
  rfl
#print axioms moving_triangle
#print axioms traj_clamp_joint
#print axioms pair_gradient
