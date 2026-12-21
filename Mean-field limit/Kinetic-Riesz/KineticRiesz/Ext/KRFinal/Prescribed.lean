module
public import KineticRiesz.Ext.KRFinal.Active
public import KineticRiesz.Impl.LaneG.FailEntMixK
public import KineticRiesz.Impl.LaneG.FailEntInternalAdm
public import KineticRiesz.Impl.LaneD.PairI1M0
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairCentralSpec
open scoped ENNReal NNReal
variable {d n : ℕ}

abbrev BaseParam (d : ℕ) := Phase d × AtPair d

def baseLaw (δ : FailData d) (j : ℕ) : Measure (BaseParam d) :=
  (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)

def prescribe (s lam : ℝ) (N : ℕ) (q : BaseParam d) : Config d 2 :=
  fun i => q.1 + pairCentral s lam N q.2 i

def prescribed (s lam : ℝ) (w : Fin n → BaseParam d) : Config d (2*n) :=
  grpJoin fun i => prescribe s lam (2*n) (w i)

theorem base_prob {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j : ℕ) :
    IsProbabilityMeasure (baseLaw δ j) := by
  obtain ⟨_,_,_,e,f,i,t,k,l⟩ := Impl.LaneC.FailIII.pair_data_facts hd hδ
  have := Impl.LaneG.Failure.isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t k l
  have := Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  unfold baseLaw
  infer_instance

theorem prescr_one (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (prescribe s lam N) (baseLaw δ j) ∧
      ∀ A, MeasurableSet A → (baseLaw δ j).map (prescribe s lam N) A ≤
        ENNReal.ofReal (C * ((N : ℝ) ^ (1 / s)) ^ d) * volume A := by
  obtain ⟨ρ,M,hM,hgrp⟩ := internalGrp_le_of_isFailData δ hd hs hsd hlam hδ
    (Impl.LaneD.PairI1Pos.i1pos d s)
  obtain ⟨K, hK, hcp⟩ := exists_cpLaw_le hδ j
  have hm := grpSize_two hd
  refine ⟨K * M / 2^(2*d) + 1, by positivity, ?_⟩
  intro N hN
  have hcpP := Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  have hi := Impl.LaneG.Failure.isProbabilityMeasure_internalLaw (Or.inl ⟨hs,hsd⟩) hδ lam N
  obtain ⟨_,_,_,e,f,i,t,k,l⟩ := Impl.LaneC.FailIII.pair_data_facts hd hδ
  have hp := Impl.LaneG.Failure.isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t k l
  let ψ := fun q : AtPair d => castCfg hm.symm (pairCentral s lam N q)
  have hψ : AEMeasurable ψ (pairParamLaw δ.π δ.ϑ δ.g) :=
    (measurable_castCfg hm.symm).comp_aemeasurable (Impl.LaneD.PairI1M0.i1m d s δ hd
      (Or.inl ⟨hs,hsd⟩) hδ lam hlam N hN)
  let F := fun q : BaseParam d => (q.1,ψ q.2)
  have hF : AEMeasurable F (baseLaw δ j) := measurable_fst.aemeasurable.prodMk
    (hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmap : (baseLaw δ j).map F = (cpLaw δ j).prod (internalLaw δ s lam N) := by
    have a := Measure.map_prod_map_of_aemeasurable (cpLaw δ j) _ aemeasurable_id hψ
    rw [Measure.map_id] at a
    rw [internalLaw, dite_eq_left hd]
    exact a.symm
  let G := grpPhase (fun X : Config d (grpSize d) => groupOrbitOf s (lam / N) X)
  have hg : Measurable G := by
    have he : G = fun (q : Phase d × Config d (grpSize d)) i => q.1 + q.2 i := by
      funext q i; simp [G,grpPhase,groupOrbitOf_zero]; rfl
    rw [he]; fun_prop
  have heq : prescribe (d := d) s lam N = (castCfg hm) ∘ G ∘ F := by
    funext q i
    simp [F, G, ψ, castCfg, grpPhase, groupOrbitOf_zero, prescribe]
    <;> rfl
  rw [heq]
  refine ⟨(measurable_castCfg hm).comp_aemeasurable (hg.comp_aemeasurable hF), ?_⟩
  intro A hA
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_castCfg hm).aemeasurable
    (hg.comp_aemeasurable hF), ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hF,
    hmap, Measure.map_apply (measurable_castCfg hm) hA]
  have hb := hgrp N hN (pairCentral_spec_ae_all δ hd hs.le hlam hδ N hN) (cpLaw δ j)
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
    hK hcp _ (measurable_castCfg hm hA)
  refine hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    ((measure_mono inter_subset_left).trans_eq (volume_castCfg_preimage hm A)))
  rw [add_mul]
  exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) (by positivity)

theorem prescr_array (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ A, MeasurableSet A →
      Measure.pi (fun _ : Fin n => baseLaw δ j) (prescribed s lam ⁻¹' A) ≤
      ENNReal.ofReal ((C * (((2*n:ℕ) : ℝ) ^ (1 / s)) ^ d) ^ n) * volume A := by
  obtain ⟨C,hC,h⟩ := prescr_one δ hd hs hsd hlam hδ j
  refine ⟨C,hC,?_⟩
  intro n hn A hA
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have := base_prob hd hδ j
  obtain ⟨hm,hb⟩ := h (2*n) (by omega)
  let c := (C * (((2*n:ℕ) : ℝ) ^ (1 / s)) ^ d).toNNReal
  let μ := baseLaw δ j
  let F := prescribe (d := d) s lam (2*n)
  have hu : μ.map F ≤ c • (volume : Measure (Config d 2)).restrict univ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.smul_apply, Measure.restrict_univ, ENNReal.smul_def, smul_eq_mul]
    exact hb _ hB
  let Φ := fun u : Fin n → BaseParam d => fun i => F (u i)
  have hΦ : AEMeasurable Φ (Measure.pi fun _ : Fin n => μ) :=
    AEMeasurable.of_eval fun i => hm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hJA : MeasurableSet (grpJoin ⁻¹' A : Set (Fin n → Config d 2)) := measurable_grpJoin hA
  change Measure.pi (fun _ : Fin n => μ) (Φ ⁻¹' (grpJoin ⁻¹' A)) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hΦ hJA, Measure.pi_map_pi (f := fun _ => F) (fun _ => hm)]
  refine (pi_mono_fin (fun _ : Fin n => μ.map F) (fun _ => c • (volume : Measure (Config d 2)).restrict univ)
    (fun _ => hu) _).trans ?_
  rw [pi_smul_restrict, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_pow, ENNReal.ofReal_pow (by positivity)]
  apply mul_le_mul' (le_refl _)
  refine (Measure.restrict_le_self _).trans_eq ?_
  have hv := map_grpBlocks_volume (Y := Phase d) 2 n
  rw [← volume_pi] at hv
  rw [← hv, Measure.map_apply measurable_grpBlocks hJA]
  congr 1
  ext Z
  simp [grpJoin_grpBlocks]

end KineticRiesz.Pro.Round
