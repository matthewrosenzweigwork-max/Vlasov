module
public import KineticRiesz.Pro.ClassChain
public import KineticRiesz.Impl.LaneP.LemEst.LE10f

/-! The region derivative of log G along a perturbed comparison path. -/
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

theorem log_rep_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hTT : T ≤ Tst) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hpos : ∀ i, 0 < compDens f₀ Ψ i t (Y t i))
    (hcut : ∀ i, χ (H*Real.log n*h (Ψ i t 0 (Y t i)))=1) :
    HasDerivWithinAt (fun r => Real.log (repDensity f₀ Ψ r (Y r)))
      (∑ i, cutScore f₀ h χ H Ψ i t (Y t i) (a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1))
      (Icc (0:ℝ) T) t := by
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 Tst := Icc_subset_Icc_right hTT
  have hst := hsub ht
  let X := fun i r => Ψ i r t (Y r i)
  let f := fun i => compDens f₀ Ψ i t
  let w := fun i => a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1
  have hX (i) : HasDerivWithinAt (X i) (0,w i) (Icc (0:ℝ) T) t :=
    pulled_deriv hd hs hsd hb hζ hΨ i hTT ht (hY i)
  have hid (i) : X i t = Y t i := congrFun (hΨ.flow_id i t hst) _
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hf (i) : Differentiable ℝ (f i) := (hreg i t hst).1.differentiable (by norm_num)
  have hD (i) : HasDerivWithinAt (fun r => Real.log (f i (X i r)))
      (cutScore f₀ h χ H Ψ i t (Y t i) (w i)) (Icc (0:ℝ) T) t := by
    have hi := (hf i (Y t i)).hasFDerivAt
    have hv : HasFDerivAt (fun v => f i ((Y t i).1,v))
        ((fderiv ℝ (f i) (Y t i)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) (Y t i).2 :=
      hi.comp _ (g := f i) (f := fun v => ((Y t i).1,v)) (hasFDerivAt_prodMk_right _ _)
    have hl := (Real.hasDerivAt_log (x := f i ((Y t i).1, (Y t i).2)) (hpos i).ne').comp_hasFDerivAt (Y t i).2 (f := fun v => f i ((Y t i).1,v)) hv
    have hl' := (Real.hasDerivAt_log (hpos i).ne').comp_hasFDerivAt _ hi
    simp only [Function.comp_def] at hl hl'
    have aux : HasFDerivAt (fun z => Real.log (f i z))
        ((f i (Y t i))⁻¹ • fderiv ℝ (f i) (Y t i)) (X i t) := by rw [hid]; exact hl'
    rw [cutScore,hcut,one_mul,ite_eq_left (hpos i)]
    change HasDerivWithinAt _ (fderiv ℝ (fun v => Real.log (f i ((Y t i).1,v))) (Y t i).2 (w i)) _ _
    rw [hl.fderiv]
    exact aux.comp_hasDerivWithinAt _ (hX i)
  have he (i) : ∀ᶠ r in 𝓝[Icc (0:ℝ) T] t, 0 < f i (X i r) :=
    ((hf i).continuous.continuousAt.comp_continuousWithinAt (hX i).continuousWithinAt).eventually
      (lt_mem_nhds (show 0 < f i (X i t) by rw [hid]; exact hpos i))
  have hEq : (fun r => Real.log (repDensity f₀ Ψ r (Y r))) =ᶠ[𝓝[Icc (0:ℝ) T] t]
      fun r => ∑ i, Real.log (f i (X i r)) := by
    filter_upwards [eventually_all.mpr he,self_mem_nhdsWithin] with r hr hr'
    have e (i) : f i (X i r) = compDens f₀ Ψ i r (Y r i) :=
      compDens_transport hΨ i (hsub hr') hst _
    rw [repDensity]
    simp only [← e]
    exact Real.log_prod (fun i _ => (hr i).ne')
  exact (HasDerivWithinAt.fun_sum fun i _ => hD i).congr_of_eventuallyEq_of_mem hEq ht

#print axioms log_rep_deriv

