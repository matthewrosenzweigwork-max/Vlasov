module

public import KineticRiesz.Impl.LaneP.LemEst.LE10Diff
public import KineticRiesz.Impl.LaneZ.LemEst.TransMeasMain
public import KineticRiesz.Impl.LaneZ.LemEst.TimeAvgNorm
public import KineticRiesz.Frozen.LaneF.AvgV

/-! LE-18. Measurability of the velocity derivative of avgU on positivity points.
P's LE10Diff directional derivative limit is applied along translated sections,
each measurable by Z's TransMeasMain. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneZ.LemEst

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c H Tst t b : ℝ} {f₀ h : Phase d → ℝ}
    {ζ : Pos d → ℝ} {χ φ : ℝ → ℝ} {side : Fin n → Fin q → ℕ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {i j : Fin n}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]


theorem aesm_velocity (ν : Measure Ω) (g : Ω → Pos d → ℝ) (v : Ω → Pos d)
    (hm : ∀ r : Pos d, AEStronglyMeasurable (fun ω => g ω (v ω + r)) ν)
    (hd : ∀ᵐ ω ∂ν, DifferentiableAt ℝ (g ω) (v ω)) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (g ω) (v ω)) ν := by
  let Q : ℕ → Ω → Pos d →L[ℝ] ℝ := fun m ω => ∑ k : Fin d,
    (((m : ℝ) + 1) * (g ω (v ω + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single k (1 : ℝ)) -
      g ω (v ω))) • (EuclideanSpace.proj k : Pos d →L[ℝ] ℝ)
  have hm0 : AEStronglyMeasurable (fun ω => g ω (v ω)) ν := by simpa using hm 0
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := Q) ?_ ?_
  · intro m
    unfold Q
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact (aestronglyMeasurable_const.mul ((hm _).sub hm0)).smul aestronglyMeasurable_const
  · filter_upwards [hd] with ω ho
    rw [clm_eq_sum_proj (fderiv ℝ (g ω) (v ω))]
    unfold Q
    exact tendsto_finsetSum _ (fun k _ => (tendsto_quot ho k).smul_const _)

theorem aesm_gradL (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (ht : t ∈ Icc (0 : ℝ) Tst) (hwin : t + Real.sqrt b ≤ Tst) (hb : 0 < b)
    (hf₀ : Measurable f₀) (hh : Continuous h) (hχ : Continuous χ) (hφ : Continuous φ)
    {a a' : Ω → Phase d} (ha : Measurable a) (ha' : Measurable a')
    (hd : ∀ᵐ ω ∂ν, DifferentiableAt ℝ (fun v =>
      avgU s hq f₀ h χ H φ N side Ψ b i j t ((a ω).1, v) (a' ω)) (a ω).2) :
    AEStronglyMeasurable (fun ω => gradL s hq f₀ h χ H φ N side Ψ b i j t (a ω) (a' ω)) ν := by
  refine aesm_velocity ν _ _ ?_ hd
  intro r
  let ι : Ω → Phase d × Phase d := fun ω => (((a ω).1, (a ω).2 + r), a' ω)
  have hι : Measurable ι := (ha.fst.prodMk (ha.snd.add measurable_const)).prodMk ha'
  have hF := aesm_transKernel hΨ i j ht hwin H b hf₀ hh hχ hφ ν ι hι
  have hw : AEStronglyMeasurable (fun x : Ω × ℝ => (1 - x.2 / Real.sqrt b))
      (ν.prod (volume.restrict (Ioc 0 (Real.sqrt b)))) :=
    (measurable_const.sub (measurable_snd.div_const _)).aestronglyMeasurable
  exact aesm_timeInt_of_prod ν (fun u ω => (1 - u / Real.sqrt b) *
    transKernel s hq f₀ h χ H φ N side Ψ b i j t u (ι ω).1 (ι ω).2)
    (Real.sqrt_pos.2 hb) (hw.mul hF)

theorem ae_compDens_pos (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (ht : t ∈ Icc (0 : ℝ) Tst) (i : Fin n) :
    ∀ᵐ z ∂(densMeas (compDens f₀ Ψ i t)), 0 < compDens f₀ Ψ i t z := by
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  let f := compDens f₀ Ψ i t
  have hZ : MeasurableSet {z | f z ≤ 0} :=
    measurableSet_le (hreg i t ht).1.continuous.measurable measurable_const
  have h0 : densMeas f {z | f z ≤ 0} = 0 := by
    unfold densMeas
    rw [withDensity_apply _ hZ]
    refine (setLIntegral_congr_fun hZ (fun z hz => ENNReal.ofReal_eq_zero.mpr
      (show f z ≤ 0 from hz))).trans ?_
    simp
  refine measure_mono_null ?_ h0
  intro z hz
  exact not_lt.mp (show ¬ 0 < f z from hz)

theorem meas_weight (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (ht : t ∈ Icc (0 : ℝ) Tst) (hh : Continuous h) (i j : Fin n) :
    Measurable (fun x : Phase d × Phase d =>
      ((h (Ψ i t 0 x.1))⁻¹)^2 + ((h (Ψ i t 0 x.1))⁻¹)^4 + ((h (Ψ j t 0 x.2))⁻¹)^2) := by
  have hback (k : Fin n) : Measurable (fun z => h (Ψ k t 0 z)) := by
    have hclamp : Measurable (fun z => h (Ψ k (clampT Tst t) 0 z)) :=
      hh.measurable.comp ((measurable_backflow hΨ k (ht.1.trans ht.2)).comp
        (measurable_const.prodMk measurable_id))
    rwa [clampT_of_mem ht] at hclamp
  have hi : Measurable (fun x : Phase d × Phase d => (h (Ψ i t 0 x.1))⁻¹) :=
    ((hback i).comp measurable_fst).inv
  have hj : Measurable (fun x : Phase d × Phase d => (h (Ψ j t 0 x.2))⁻¹) :=
    ((hback j).comp measurable_snd).inv
  exact ((hi.pow_const (2 : ℕ)).add (hi.pow_const (4 : ℕ))).add (hj.pow_const (2 : ℕ))

end KineticRiesz.Pro.Est
