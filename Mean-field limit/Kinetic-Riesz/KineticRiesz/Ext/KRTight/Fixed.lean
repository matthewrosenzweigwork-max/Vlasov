module
public import KineticRiesz.Ext.KRTight.Tightness
public import KineticRiesz.Ext.KRTight.Eventual
public import KineticRiesz.Frozen.LaneC.ThmMain

/-! Transfer to the actual time marginal, with the prescribed zero value on breakdown. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

local instance : MeasurableSpace (Hq d q) := borel _
local instance : BorelSpace (Hq d q) := ⟨rfl⟩


theorem zeta_fixed_tight (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hq : (d:ℝ) < q) (t : Icc (0:ℝ) T) :
    IsTightMeasureSet (range fun N => (Q N).map fun Z => zeta hq hf hsol N Z t) := by
  classical
  have ht : ENNReal.ofReal T < vlasovTStar K w f₀ := by simpa using hT
  obtain ⟨u,Ψ,hu,huniq,hmain⟩ :=
    KineticRiesz.thm_main hd K s hs hK2 CK hKb hr w f₀ hw hf T hT0 ht Q
      (fun _ => inferInstance) hQ
  obtain ⟨hm,hc⟩ := (hmain (fun N => ((N:ℝ)-1)⁻¹) (Or.inl rfl)).2.2.1
  let P := fun N => lawAt (newtonField K) T (Q N) t
  have hcont : ContiguousTo P (prodLaw (f t)) := by
    rw [(huniq f Φ hsol t t.2).1]
    exact hc (fun _ => t)
  have hP (N : ℕ) : IsFiniteMeasure (P N) := by
    unfold P lawAt
    infer_instance
  have : IsProbabilityMeasure (densMeas (f t)) :=
    KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  have hiid := iid_eta_tight hq t f
  have htrans := tight_contiguous hcont (fun N => eta hq f N t)
    (fun N => (eta_cont hq f N t).measurable) hiid
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htrans ⊢
  intro ε hε
  obtain ⟨L,hL,hb⟩ := htrans ε hε
  have hcL : IsCompact (insert 0 L) := hL.insert 0
  refine ⟨insert 0 L,hcL,?_⟩
  rintro _ ⟨N,rfl⟩
  have hZ : Measurable (fun Z => zeta hq hf hsol N Z t) :=
    (continuous_eval_const t).measurable.comp (zeta_measurable hq hf hsol hK2 hKb hs N)
  have hh : (P N).map (eta hq f N t) Lᶜ ≤ ε := hb _ (mem_range_self N)
  rw [Measure.map_apply (eta_cont hq f N t).measurable hL.measurableSet.compl,
    show P N = (Q N).map (fun Z => particlePath (newtonField K) T Z t) from rfl,
    Measure.map_apply_of_aemeasurable (show AEMeasurable (fun Z => particlePath (newtonField K) T Z t) (Q N) from hm N t)
      (hL.measurableSet.compl.preimage (eta_cont hq f N t).measurable)] at hh
  rw [Measure.map_apply hZ hcL.measurableSet.compl]
  refine (measure_mono ?_).trans hh
  intro Z hZ'
  change zeta hq hf hsol N Z t ∉ insert 0 L at hZ'
  by_cases hS : SurvivesUniquelyOn (newtonField K) T Z
  · simp only [zeta,ContinuousMap.coe_mk,ite_eq_left hS] at hZ'
    exact fun h => hZ' (mem_insert_of_mem 0 h)
  · simp [zeta,hS] at hZ'

#print axioms zeta_fixed_tight
end KineticRiesz.Pro.Fluct
