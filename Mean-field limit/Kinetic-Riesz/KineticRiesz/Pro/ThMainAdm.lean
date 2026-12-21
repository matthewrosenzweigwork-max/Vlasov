module

public import KineticRiesz.Pro.ThMainData
public import KineticRiesz.Impl.LaneA.LemEstAxes
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneG.Failure
variable {n : ℕ} {sd : Fin n → Fin q → ℕ} {X : Measure (DataSp d q n sd)}

theorem dummy (hd : 1 ≤ d) (hq : 2*q ≤ d) (sd : Fin n → Fin q → ℕ) :
    ∃ ξ : DataSp d q n sd, Function.Injective (fun a => (arrayMap hq ξ a).1) := by
  let ι := Σ i, GridIdx (sd i)
  let e := Fintype.equivFin ι
  let u := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1:ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  let ξ : DataSp d q n sd := (0, (fun i j => ((e ⟨i,j⟩).val : ℝ) • u), 0)
  have he (a : ι) : ‖(arrayMap hq ξ a).1‖ = (e a).val := by
    simp [ξ,arrayMap,phaseRotation,norm_planeRotation,norm_smul,hu]
  refine ⟨ξ, fun a b hab => e.injective (Fin.ext ?_)⟩
  have h := congrArg norm hab
  change ‖(arrayMap hq ξ a).1‖ = ‖(arrayMap hq ξ b).1‖ at h
  rw [he,he] at h
  exact_mod_cast h

theorem raw_inj (hd : 1 ≤ d) {a : ℝ} (h : rawQ f a (arrayLaw hq N X)) :
    ∀ᵐ ξ ∂X, Function.Injective (fun i => (arrayMap hq ξ i).1) := by
  classical
  obtain ⟨_,A,hp,_,_,_,_,he,_⟩ := h
  let I := Fin N ≃ Σ i, GridIdx (sd i)
  have : Nonempty I := by
    by_contra! hempty
    have hz : arrayLaw hq N X = 0 := by
      rw [arrayLaw, Finset.sum_of_isEmpty, smul_zero]
    have h1 := measure_univ (μ:=configMeas A)
    rw [he,hz] at h1
    exact zero_ne_one h1
  let B := {Z : Config d N | ¬NoCollision Z}
  have hB : arrayLaw hq N X B = 0 := by
    rw [← he]
    exact withDensity_absolutelyContinuous _ _ (volume_collision hd)

  obtain ⟨e⟩ := (inferInstance : Nonempty I)
  rw [arrayLaw,Measure.smul_apply,smul_eq_mul,Measure.coe_finsetSum,Finset.sum_apply] at hB
  have hsum := (mul_eq_zero.mp hB).resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hsingle := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hsum e
    (Finset.mem_univ _)
  have hb : ∀ᵐ Z ∂X.map (fun ξ => fun i => arrayMap hq ξ (e i)), NoCollision Z :=
    ae_iff.mpr hsingle
  filter_upwards [ae_of_ae_map (labelled_measurable hq e).aemeasurable hb] with ξ hξ
  intro i j hij
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  exact congrArg e (of_not_not fun h => hξ i j h hij)

#print axioms raw_inj

theorem admissible (hd : 1 ≤ d) (hq0 : 0 < q) (hp : ∀ N, IsProbabilityMeasure (Ξ N))
    {b : ℕ → ℝ} (hraw : ∀ᶠ N in atTop, rawQ f (1-b N) (arrayLaw hq N (Ξ N)))
    (hnoise : ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2) :
    ∃ Ξ', AdmData hq θ nG side Ξ' ∧ ∀ᶠ N in atTop, Ξ' N = Ξ N := by
  classical
  choose x hx using fun N => dummy hd hq (side N)
  let Ξ' (N) := if rawQ f (1-b N) (arrayLaw hq N (Ξ N)) then Ξ N else Measure.dirac (x N)
  have he : ∀ᶠ N in atTop, Ξ' N = Ξ N := hraw.mono fun N h => ite_eq_left h
  refine ⟨Ξ',⟨?_,?_,?_, fun h => False.elim (hq0.ne' h)⟩,he⟩
  · intro N
    unfold Ξ'
    split <;> infer_instance
  · intro N
    unfold Ξ'
    split
    · rename_i h
      exact raw_inj hd h
    · have hm : MeasurableSet {ξ : DataSp d q (nG N) (side N) |
          Function.Injective (fun a => (arrayMap hq ξ a).1)} := by
        simp only [Function.Injective,Set.ofPred_forall]
        refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab,imp_false]
          exact (measurableSet_eq_fun (array_vertex_meas hq a).fst (array_vertex_meas hq b).fst).compl
      exact (ae_dirac_iff hm).mpr (hx N)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he,hnoise] with N heN hn
    rw [heN]
    exact (ae_iff.mp hn).symm


theorem likelihood (hp : ∀ N, IsProbabilityMeasure (Ξ N))
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hrep : ∀ᶠ N in atTop, (Ξ N).map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw f (nG N))
    {κ : ℝ} (hκ : 0 < κ) : LikeCond f κ nG side Ξ := by
  classical
  let U := fun N => (Ξ N).map Prod.fst
  let V := fun N => (nG N:ℝ≥0∞)^κ • prodLaw f (nG N)
  have h : ∀ᶠ N in atTop, U N ≤ V N := by
    filter_upwards [hrep,((tendsto_rpow_atTop hκ).comp hn).eventually (eventually_ge_atTop 2)]
      with N hN hN'
    refine hN.trans ?_
    have h2 : (2:ℝ≥0∞) ≤ (nG N:ℝ≥0∞)^κ := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hκ.le]
      norm_num [Function.comp_def] at hN'
      convert ENNReal.ofReal_le_ofReal hN' using 1
      norm_num
    exact fun S => mul_le_mul_left h2 _
  refine ⟨fun N => if U N ≤ V N then U N else 0,?_,?_,?_⟩
  · intro N
    change (if U N ≤ V N then U N else 0) ≤ U N
    split
    · exact le_rfl
    · exact Measure.zero_le _
  · intro N
    change (if U N ≤ V N then U N else 0) ≤ V N
    split
    · assumption
    · exact Measure.zero_le _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with N hN
    simp only [ite_eq_left hN,U,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
      measure_univ]

#print axioms admissible
#print axioms likelihood

theorem radius_data (hb : BumpForm q hq f)
    (hrep : ∀ᶠ N in atTop, (Ξ N).map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw f (nG N)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, ∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1 := by
  obtain ⟨hf,hfs,-⟩ := bump_props hb
  have := restore_densMeas_isProb hf
  obtain ⟨c,h,hb⟩ := hb
  obtain ⟨δ,_,hδ,hbd⟩ := LemEst.axes_of_angMom_conserved
    (show BumpWith q hq c h f from hb) (Φ:=fun _ z => z) (Tst:=0)
      continuous_snd.continuousOn (fun _ _ _ _ _ => rfl)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hrep] with N hn
  have hae : ∀ᵐ Z ∂prodLaw f (nG N), ∀ i, f (Z i) ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact (support_all (prod_symm _ hf) i
      (measurePreserving_eval (fun _ : Fin (nG N) => densMeas f) i).map_eq
      hfs.continuous.measurable).mono fun _ h => h i
  have hξ := ae_of_ae_map measurable_fst.aemeasurable ((restore_ac_of_le_smul hn).ae_le hae)
  filter_upwards [hξ] with ξ hne
  exact fun i => (hbd 0 (left_mem_Icc.mpr le_rfl) _ (subset_tsupport f (hne i))).2

#print axioms radius_data

