module
public import KineticRiesz.Ext.KRLaw.Core
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneC.FailIII

theorem tendsto_radIn (R : ℝ) : Tendsto (fun j => radIn j R) atTop (𝓝 R) := by
  simpa only [radIn,sub_zero,one_mul] using ((gap_zero 2).const_sub 1).mul_const R

theorem radial_prob_full {f : ℝ → ℝ} {R : ℝ} (hc : Continuous (fun x : Pos d => f ‖x‖))
    (hp : ∀ x : Pos d, ‖x‖ < R → 0 < f ‖x‖)
    (hz : ∀ x : Pos d, R ≤ ‖x‖ → f ‖x‖ = 0)
    (hi : ∫ x : Pos d, f ‖x‖ = 1) :
    let μ := (volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (f ‖x‖)
    IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, ‖x‖ < R := by
  have hnn : ∀ x : Pos d, 0 ≤ f ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ R with h|h
    · exact (hp x h).le
    · exact (hz x h).ge
  refine ⟨isProbabilityMeasure_withDensity_ofReal volume hnn hi,?_⟩
  apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
  exact Eventually.of_forall fun x hx => lt_of_not_ge fun h => hx (by simp [hz x h])

theorem centerCut_mass {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    Tendsto (fun j => cpLaw δ j (centerCut δ (j-1))) atTop (𝓝 1) := by
  obtain ⟨_,_,hC,hP,a,b,c,e,m,n,_⟩ := id hδ
  obtain ⟨h1,h2⟩ := radial_prob_full hC.continuous a b m
  obtain ⟨h3,h4⟩ := radial_prob_full hP.continuous c e n
  let μ := ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)).prod
    ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rP ‖x‖))
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have ha : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ centerCut δ j := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
      Measure.quasiMeasurePreserving_snd.ae h4] with x hx hy
    exact ((tendsto_radIn _).eventually (le_mem_nhds hx)).and
      ((tendsto_radIn _).eventually (le_mem_nhds hy))
  have hu : Tendsto (fun j : ℕ => μ (centerCut δ j ∩ centerCut δ (j-1))) atTop (𝓝 1) := by
    apply mass_full (fun j => (centerCut_meas δ j).inter (centerCut_meas δ (j-1)))
    filter_upwards [ha] with x hx
    exact hx.and ((tendsto_sub_atTop_nat 1).eventually hx)
  have hcp (j : ℕ) : cpLaw δ j = μ[|centerCut δ j] := by
    have eq : centerCut δ j = Metric.closedBall 0 (radIn j δ.ρC) ×ˢ
        Metric.closedBall 0 (radIn j δ.ρP) := by
      ext x
      simp [centerCut,Metric.mem_closedBall]
    rw [eq]; rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds
  · intro j
    dsimp only
    rw [hcp,cond_apply (centerCut_meas δ _)]
    exact le_mul_of_one_le_left' (ENNReal.one_le_inv.mpr prob_le_one)
  · intro j
    have := isProbabilityMeasure_cpLaw hδ j
    exact prob_le_one

theorem core_mass (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    Tendsto (fun j => params δ j (core δ j)) atTop (𝓝 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := id hδ
  obtain ⟨_,e,f,_,_,_,i,t,_,_,hcap⟩ := hpair hd
  obtain ⟨_,_,_,_,k,_,l,_⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t k l
  simp only [core,params,Measure.prod_prod]
  simpa only [one_mul] using ENNReal.Tendsto.mul (centerCut_mass hδ) (by simp)
    (ENNReal.Tendsto.mul (pairCut_mass hd hδ) (by simp) shiftCut_mass (by simp)) (by simp)

end KineticRiesz.Pro.Round
