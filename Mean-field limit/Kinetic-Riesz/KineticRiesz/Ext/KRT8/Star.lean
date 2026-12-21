module
public import KineticRiesz.Ext.KRT8.Impulses
public import KineticRiesz.Ext.KRTight.Cutoff
public import KineticRiesz.Ext.KRTag.TaggedResponse

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct KineticRiesz.Pro.Fluct KineticRiesz.Pro.Tagged SchwartzMap
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A coordinate projection with the product metric cannot enlarge convergence tails. -/
theorem coordinate {E : Type} [NormedAddCommGroup E] {ι : Type} {l : Filter ι}
    {X : ι → Ω → Fin k → E} {Y : Ω → Fin k → E} (h : TendstoInMeasure P X l Y)
    (i : Fin k) :
    TendstoInMeasure P (fun n ω => X n ω i) l (fun ω => Y ω i) := by
  refine tendstoInMeasure_iff_norm.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_norm.mp h ε hε) (fun _ => bot_le) ?_
  exact fun n => measure_mono fun ω hω => le_trans hω (norm_le_pi_norm (X n ω - Y ω) i)

/-- Transfer convergence in the product norm to a discrepancy dominated by the
sum-norm factor from the frozen space. -/
theorem star_tendsto {E : Type} [NormedAddCommGroup E] {ι : Type} {l : Filter ι}
    {X : ι → Ω → E} {Y : Ω → E} (h : TendstoInMeasure P X l Y)
    (D : ι → Ω → ℝ≥0∞) (hd : ∀ᶠ n in l, ∀ ω, D n ω ≤ (m+1:ℝ≥0∞) * ‖X n ω - Y ω‖ₑ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ D n ω}) l (𝓝 0) := by
  have ht := tendstoInMeasure_iff_norm.mp h (ε / (m+1 : ℝ)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hd] with n hn
  refine measure_mono fun ω hω => ?_
  have he : ENNReal.ofReal ε ≤ ENNReal.ofReal ((m+1:ℝ) * ‖X n ω - Y ω‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, ENNReal.ofReal_add (by positivity)
      (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact le_trans hω (hn ω)
  exact (div_le_iff₀' (by positivity)).mpr
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he)

theorem coordinate_dist {E : Type} [NormedAddCommGroup E] {ι : Type} {l : Filter ι}
    {X : ι → Ω → Fin k → E} {Y : Ω → Fin k → E}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ dist (X n ω) (Y ω)}) l (𝓝 0))
    (i : Fin k) :
    TendstoInMeasure P (fun n ω => X n ω i) l (fun ω => Y ω i) := by
  have h' : TendstoInMeasure P X l Y := tendstoInMeasure_iff_dist.mpr h
  exact coordinate h' i

theorem product_independent {A F : Type} [MeasurableSpace A] [MeasurableSpace F]
    (ν : Measure A) (μ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IndepFun Prod.snd Prod.fst (ν.prod μ) := by
  apply IndepFun.symm
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
    measure_univ, one_smul, one_smul]
  exact Measure.map_id
#print axioms product_independent
#print axioms star_tendsto
end KineticRiesz.Pro.T8
