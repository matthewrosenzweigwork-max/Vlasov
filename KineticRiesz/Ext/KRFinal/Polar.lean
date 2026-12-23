module
public import KineticRiesz.Ext.KRLaw.Data
public import KineticRiesz.Ext.KRObs.Block
public import KineticRiesz.Impl.LaneC.FailIII.PairMember
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII
open scoped ENNReal

variable {d : ℕ}
abbrev Extra (d : ℕ) := Pos d × ℝ
abbrev AtPair (d : ℕ) := ℝ × Pos d × Pos d × ℝ

def turned (o : Bool) (x : Pos d) : Pos d := if o then srcS d x else x
def pick (o : Bool) (q : AtPair d) : Pos d × Extra d :=
  if o then (q.1 • srcS d q.2.2.1, q.2.1, q.2.2.2)
  else (q.1 • q.2.1, srcS d q.2.2.1, q.2.2.2)

def remLaw (δ : FailData d) : Measure (Extra d) :=
  (capN δ.g).prod (volume.withDensity fun x => ENNReal.ofReal (δ.ϑ x))

theorem mp_polar {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    MeasurePreserving (fun p : ℝ × Pos d => p.1 • p.2)
      ((volume.withDensity fun r => ENNReal.ofReal (δ.π r)).prod (capN δ.g))
      (capLawPlus δ.π δ.g) := by
  obtain ⟨a,b,c,e,f,i,j,k,l⟩ := pair_data_facts hd hδ
  obtain ⟨hA,hD,hB⟩ := pairParamLaw_probs e f i j k l
  have hm : Measurable (fun p : ℝ × Pos d => p.1 • p.2) := measurable_fst.smul measurable_snd
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm, lintegral_capLawPlus a b c hF]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

theorem mp_turn (g : Pos d → ℝ) :
    MeasurePreserving (srcS d) ((capN g).map (srcS d)) (capN g) := by
  have m := (srcS d).continuous.measurable
  refine ⟨m, ?_⟩
  rw [Measure.map_map m m, show (srcS d) ∘ (srcS d) = id from funext (srcS_srcS d),
    Measure.map_id]

theorem mp_swap12 {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (A : Measure α) (B : Measure β) (C : Measure γ) [SFinite A] [SFinite B] [SFinite C] :
    MeasurePreserving (fun x : α × β × γ => (x.2.1, x.1, x.2.2))
      (A.prod (B.prod C)) (B.prod (A.prod C)) := by
  exact (measurePreserving_prodAssoc B A C).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id C)).comp
      (measurePreserving_prodAssoc A B C).symm)

theorem mp_pick {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (o : Bool) :
    MeasurePreserving (pick o) (pairParamLaw δ.π δ.ϑ δ.g)
      ((capLawPlus δ.π δ.g).prod (remLaw δ)) := by
  obtain ⟨_,_,_,e,f,i,j,k,l⟩ := pair_data_facts hd hδ
  obtain ⟨hA,hD,hB⟩ := pairParamLaw_probs e f i j k l
  let A := (volume : Measure ℝ).withDensity fun r => ENNReal.ofReal (δ.π r)
  let B := capN δ.g
  let D := (volume : Measure ℝ).withDensity fun r => ENNReal.ofReal (δ.ϑ r)
  have h1 := (MeasurePreserving.id A).prod ((MeasurePreserving.id B).prod
    ((mp_turn δ.g).prod (MeasurePreserving.id D)))
  have h2 := ((mp_polar hd hδ).prod (MeasurePreserving.id (B.prod D))).comp
    (measurePreserving_prodAssoc A B (B.prod D)).symm
  cases o
  · exact h2.comp h1
  · exact h2.comp (((MeasurePreserving.id A).prod (mp_swap12 B B D)).comp h1)

end KineticRiesz.Pro.Round
