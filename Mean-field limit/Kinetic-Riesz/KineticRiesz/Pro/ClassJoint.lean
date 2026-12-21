module
public import KineticRiesz.Pro.ClassMoment
public import KineticRiesz.Impl.LaneA.BumpIdent

/-! Joint measurability for the fluctuation integrated along the stopped
representative flow. Only positive times in the given interval are used. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T : ℝ}
variable {μ h : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

lemma centered_param_meas {X : Type*} [MeasurableSpace X] {J : Pos d → Pos d → Pos d}
    (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2))
    {x y : X → Pos d} (hx : Measurable x) (hy : Measurable y)
    {f : X → Phase d → ℝ} (hf : Measurable (Function.uncurry f)) (a : ℝ) :
    Measurable (fun p => a • (J (x p) (y p) - ∫ z, J (x p) z.1 ∂densMeas (f p))) := by
  have heq (p) : ∫ z, J (x p) z.1 ∂densMeas (f p) =
      ∫ z : Phase d, (ENNReal.ofReal (f p z)).toReal • J (x p) z.1 := by
    have hfp : Measurable (f p) := hf.comp (show Measurable (fun z : Phase d => (p,z)) by fun_prop)
    unfold densMeas
    rw [integral_withDensity_eq_integral_toReal_smul hfp.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : Measurable (fun p => ∫ z, J (x p) z.1 ∂densMeas (f p)) := by
    simp_rw [heq]
    have hF : Measurable (fun w : X × Phase d =>
        (ENNReal.ofReal (f w.1 w.2)).toReal • J (x w.1) w.2.1) :=
      hf.ennreal_ofReal.ennreal_toReal.smul
        (hJ.comp ((hx.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  exact ((hJ.comp (hx.prodMk hy)).sub hi).const_smul a

def pathFluct (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (μ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (hT : 0 ≤ T)
    (Y : ℝ → (Fin n → Phase d) → Fin n → Phase d) (i : Fin n)
    (x : Fin n → Phase d) (t : ℝ) : ℝ :=
  ‖fluct s hq N side μ Ψ (projIcc 0 T hT t) i (Y t x i) (Y t x)‖

lemma pathFluct_meas (s : ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (hT : 0 ≤ T)
    (hb : BumpWith q hq c h μ)
    (hΨ : ∀ j, ContinuousOn (fun p : ℝ × Phase d => h (Ψ j p.1 0 p.2)) (Icc (0 : ℝ) T ×ˢ univ))
    {Y : ℝ → (Fin n → Phase d) → Fin n → Phase d}
    (hY : Measurable (fun p : (Fin n → Phase d) × ℝ => Y p.2 p.1)) (i : Fin n) :
    Measurable (Function.uncurry (pathFluct s hq N side μ Ψ hT Y i)) := by
  let X := (Fin n → Phase d) × ℝ
  have hX (j) : Measurable (fun p : X => (Y p.2 p.1 j).1) :=
    ((measurable_pi_apply j).comp hY).fst
  have hF (j) : Measurable (Function.uncurry (fun p : X =>
      compDens μ Ψ j (projIcc 0 T hT p.2))) := by
    have hcont := Impl.LaneP.LemEst.continuous_hflow_clamp hT j (hΨ j)
    have hglue : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    rw [LaneA.bumpWith_eq hb]
    exact (continuous_const.mul (hglue.comp
      (hcont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).measurable
  have hsum (j : Fin n) : Measurable (fun p : X =>
      centeredKernel μ N side Ψ (angAvgForce s q hq) j (projIcc 0 T hT p.2) (Y p.2 p.1 i) (Y p.2 p.1 j)) :=
    centered_param_meas (J := angAvgForce s q hq)
      (Impl.LaneP.LemEst.measurable_angAvgForce_joint s q hq) (hX i) (hX j) (hF j)
      ((n : ℝ) * gridWeight N side j)
  exact ((Finset.measurable_fun_sum (Finset.univ.erase i) fun j _ => hsum j).const_smul
    (n : ℝ)⁻¹).norm

end KineticRiesz.Pro.Class
