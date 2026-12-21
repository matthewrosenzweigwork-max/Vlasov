module
public import KineticRiesz.Ext.KRFinal.Active
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}

def dur (o : Bool) : Set ℝ := Icc (side o - 1/4) (side o + 1/4)
def activeWeight (δ : FailData d) (j : ℕ) (o : Bool) (x : KRObs.Active d) : ℝ≥0∞ :=
  ENNReal.ofReal (restrDens δ.rC (radIn j δ.ρC) x.1) *
    (ENNReal.ofReal (restrDens δ.rP (radIn j δ.ρP) x.2.1) *
      (ENNReal.ofReal (polarDens δ.π δ.g x.2.2.1) * (dur o).indicator (fun _ => 2) x.2.2.2))

theorem tauLaw_eq (o : Bool) : tauLaw o = volume.withDensity ((dur o).indicator fun _ => 2) := by
  ext A hA
  have hm : MeasurableSet (dur o) := measurableSet_Icc
  rw [withDensity_apply _ hA, lintegral_indicator hm, setLIntegral_const,
    Measure.restrict_apply hm, inter_comm]
  simp [tauLaw, Measure.restrict_apply hA, dur]

theorem activeLaw_eq {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (j : ℕ) (o : Bool) :
    activeLaw δ j o = volume.withDensity (activeWeight δ j o) ∧
    Measurable (activeWeight δ j o) := by
  obtain ⟨a,_,c,_,_,_,_,k,_⟩ := pair_data_facts hd hδ
  obtain ⟨-, -, hCs, hPs, -⟩ := hδ
  have hC := (measurable_restrDens hCs.continuous (radIn j δ.ρC)).ennreal_ofReal
  have hP := (measurable_restrDens hPs.continuous (radIn j δ.ρP)).ennreal_ofReal
  have hW := (measurable_polarDens a c).ennreal_ofReal
  have hT : Measurable ((dur o).indicator fun _ => (2 : ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Icc
  have hWT : Measurable (fun z : Pos d × ℝ => ENNReal.ofReal (polarDens δ.π δ.g z.1) * (dur o).indicator (fun _ => 2) z.2) := (hW.comp measurable_fst).mul (hT.comp measurable_snd)
  have hPWT : Measurable (fun z : Pos d × Pos d × ℝ => ENNReal.ofReal (restrDens δ.rP (radIn j δ.ρP) z.1) * (ENNReal.ofReal (polarDens δ.π δ.g z.2.1) * (dur o).indicator (fun _ => 2) z.2.2)) := (hP.comp measurable_fst).mul (hWT.comp measurable_snd)
  refine ⟨?_,(hC.comp measurable_fst).mul (hPWT.comp measurable_snd)⟩
  unfold activeLaw densLaw
  rw [capLawPlus_eq (by omega : 1 ≤ d) a c k, tauLaw_eq, prod_withDensity hW hT,
    prod_withDensity hP hWT, prod_withDensity hC hPWT]
  rfl

theorem activeWeight_finite (δ : FailData d) (j : ℕ) (o : Bool) (x : KRObs.Active d) :
    activeWeight δ j o x ≠ ⊤ := by
  unfold activeWeight
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_))
  simp only [Set.indicator]
  split <;> norm_num
end KineticRiesz.Pro.Round
