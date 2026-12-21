module
public import KineticRiesz.Ext.KRTagMoment.TagError
public import KineticRiesz.Ext.KRTag.ImpulseCont
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
local notation "I" => Icc (0:ℝ) T

def averaged (i : Fin N) (b : Phase d → Phase d → Pos d) (Z : Config d N) :=
  (Real.sqrt N / (N-1:ℝ)) • ∑ j ∈ Finset.univ.erase i, b (Z i) (Z j)

def fee (K : Pos d → Pos d) (ρ : Phase d → ℝ)
    (b a : Phase d → Phase d → Pos d) (i : Fin N) (Z : Config d N) :=
  ‖averaged i b Z‖ + ‖averaged i a Z‖ + ‖tagDerivative K ρ b i Z‖

def Bpair (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : I → I → Phase d → Phase d) (β : ℝ) (j : ℕ) (t : I) :=
  let r := (1/2:ℝ)^j
  centerSecond (f t) (scoreFreeB K χ Zf r (r^β) t)

def Apair (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : I → I → Phase d → Phase d) (β : ℝ) (j : ℕ) (t : I) :=
  let r := (1/2:ℝ)^j
  centerSecond (f t) (scoreFreeA K χ Zf r (r^β) t)

def cost (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : I → I → Phase d → Phase d) (β : ℝ) (lo hi : ℕ)
    (i : Fin N) (t : I) (Z : Config d N) :=
  ∑ j ∈ Finset.Ico lo hi, fee K (f t) (Bpair K χ f Zf β j t) (Apair K χ f Zf β j t) i Z

theorem fee_meas (hK : Measurable K)
    (hf : Continuous fun q : ℝ × Pos d => vlasovForce K (f (clampT T q.1)) q.2)
    {b a : I → Phase d → Phase d → Pos d}
    (hb : Continuous fun q : I × Phase d × Phase d => b q.1 q.2.1 q.2.2)
    (ha : Continuous fun q : I × Phase d × Phase d => a q.1 q.2.1 q.2.2)
    (i : Fin N) :
    Measurable (fun q : I × Config d N => fee K (f q.1) (b q.1) (a q.1) i q.2) := by
  let g (q : I × Phase d × Phase d) (v : Pos d × Pos d) :=
    b q.1 (q.2.1.1,v.1) (q.2.2.1,v.2)
  have hg : Continuous (Function.uncurry g) :=
    hb.comp (show Continuous fun p : (I × Phase d × Phase d) × Pos d × Pos d =>
      (p.1.1,(p.1.2.1.1,p.2.1),(p.1.2.2.1,p.2.2)) by fun_prop)
  have hd (j : Fin N) : Measurable fun q : I × Config d N =>
      velPairFDeriv (b q.1) (q.2 i) (q.2 j) :=
    (measurable_fderiv_with_param ℝ (f:=g) hg).comp (show Measurable
      fun q : I × Config d N => ((q.1,q.2 i,q.2 j),(q.2 i).2,(q.2 j).2) by fun_prop)
  have he (j : Fin N) : Measurable fun q : I × Config d N =>
      errorForce K (f q.1) q.2 j := by
    have hz (l : Fin N) : Measurable fun q : I × Config d N => (q.2 l).1 := by fun_prop
    have hn : Measurable fun q : I × Config d N => (newtonField K q.2 j).2 := by
      simp only [newtonField,pairField]
      exact (Finset.measurable_sum _ (fun l _ =>
        hK.comp ((hz j).sub (hz l)))).const_smul (((N:ℝ)-1)⁻¹)
    have hF := hf.measurable.comp (show Measurable
      fun q : I × Config d N => ((q.1:ℝ),(q.2 j).1) by fun_prop)
    simp only [Function.comp_def,show ∀ t : I, clampT T t = t from fun t => projIcc_val T.2 t] at hF
    exact hn.sub hF
  have hA {c : I → Phase d → Phase d → Pos d}
      (hc : Continuous fun q : I × Phase d × Phase d => c q.1 q.2.1 q.2.2) :
      Measurable fun q : I × Config d N => averaged i (c q.1) q.2 :=
    (Finset.measurable_sum (Finset.univ.erase i) (fun j _ => hc.measurable.comp
      (show Measurable fun q : I × Config d N => (q.1,q.2 i,q.2 j) by fun_prop))).const_smul (Real.sqrt N / (N-1:ℝ))
  refine ((hA hb).norm.add (hA ha).norm).add (Measurable.norm ?_)
  exact (Finset.measurable_sum (Finset.univ.erase i) (fun j _ =>
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hd j).prodMk ((he i).prodMk (he j))))).const_smul (Real.sqrt N / (N-1:ℝ))

#print axioms fee_meas
end KineticRiesz.Pro.Tagged
