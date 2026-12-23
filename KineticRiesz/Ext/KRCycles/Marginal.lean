module
public import KineticRiesz.Ext.KRCycles.Translate
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}

theorem disintegrate (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j : ℕ) (o : Bool)
    {F : KRObs.Active d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂activeLaw δ j o =
    ∫⁻ w, ∫⁻ τ, ∫⁻ x, F (x.1, x.2, w, τ) ∂cpLaw δ j ∂tauLaw o ∂capLawPlus δ.π δ.g := by
  have := cap_prob hd hδ
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  let W := (capLawPlus δ.π δ.g).prod (tauLaw o)
  let C : Measure (Pos d) := densLaw (restrDens δ.rC (radIn j δ.ρC))
  let P : Measure (Pos d) := densLaw (restrDens δ.rP (radIn j δ.ρP))
  have hC : SFinite C := by unfold C densLaw; infer_instance
  have hP : SFinite P := by unfold P densLaw; infer_instance
  have hW : SFinite W := by unfold W; infer_instance
  let a : ((Pos d × Pos d) × Pos d × ℝ) ≃ᵐ KRObs.Active d := MeasurableEquiv.prodAssoc
  have hm : MeasurePreserving a ((cpLaw δ j).prod W) (activeLaw δ j o) := by
    rw [cpLaw_eq_densLaw hδ j]
    exact measurePreserving_prodAssoc C P W
  have e := lintegral_map hF hm.measurable (μ := (cpLaw δ j).prod W)
  rw [hm.map_eq] at e
  have hv : Measurable (fun y : (Pos d × Pos d) × Pos d × ℝ => F (a y)) := hF.comp hm.measurable
  rw [e, lintegral_prod_symm _ hv.aemeasurable]
  exact lintegral_prod _ hv.lintegral_prod_left.aemeasurable

theorem cap_bound (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    ∃ B : ℝ, ∀ᵐ u ∂capLawPlus δ.π δ.g, ‖u‖ ≤ B := by
  obtain ⟨a,b,c,_,_,_,_,i,_⟩ := pair_data_facts hd hδ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,_⟩ := hδ
  obtain ⟨_,_,_,hs,_⟩ := hp hd
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨B,?_⟩
  rw [capLawPlus_eq (by omega : 1 ≤ d) a c i, ae_withDensity_iff
    (measurable_polarDens a c).ennreal_ofReal]
  refine ae_of_all _ fun u hu => ?_
  have hπ : δ.π ‖u‖ ≠ 0 := fun z => hu (by simp [polarDens,z])
  have h := hB (subset_tsupport _ hπ)
  simpa using h

theorem tau_bound (o : Bool) : ∀ᵐ τ ∂tauLaw o, |τ| ≤ 2 := by
  rw [tauLaw]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  obtain ⟨a,b⟩ := hτ
  cases o <;> simp only [side, Bool.false_eq_true, ite_false, ite_true] at a b <;>
    rw [abs_le] <;> constructor <;> linarith

theorem fixed_pair (hd : 2 ≤ d) (hδ : IsFailData d s δ) (y : Phase d) :
    (∫⁻ w, fixed δ w y ∂capLawPlus δ.π δ.g) +
    (∫⁻ w, fixed δ (-w) y ∂capLawPlus δ.π δ.g) =
    2 * ENNReal.ofReal (failF δ s y) := by
  have hP' := hδ.2.2.2.1
  have m : Measurable (fun w => fixed δ w y) := by
    unfold fixed
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hP'.continuous.comp (continuous_const.sub continuous_id)).measurable)
  have e := sum_sgn_lintegral_capLawPlus (π := δ.π) (g := δ.g) m
  simp [Fin.sum_univ_two, pairSgn] at e
  rw [e, ofReal_failF_pair hd hδ]
  obtain ⟨_,_,_,hP,hCpos,hC0,_⟩ := hδ
  have hC : 0 ≤ δ.rC ‖y.1‖ := by
    rcases lt_or_ge ‖y.1‖ δ.ρC with a|a
    · exact (hCpos y.1 a).le
    · exact (hC0 y.1 a).ge
  have mh : Measurable (fun u => ENNReal.ofReal (δ.rP ‖y.2 - u‖)) :=
    (hP.continuous.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ mh]
  congr 1
  exact lintegral_congr fun u => ENNReal.ofReal_mul hC

end KRCycles
end
