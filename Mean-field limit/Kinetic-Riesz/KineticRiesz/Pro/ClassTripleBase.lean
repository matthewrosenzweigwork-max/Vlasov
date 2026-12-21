module
public import KineticRiesz.Impl.LaneB.LemStatsD2

/-! TC-7, distinct labels. The argument of LemStatsD2 generalizes to different
coordinate laws and a different kernel on each triple. For p > 3/2 the full
force admits a conditional p moment, so no second-moment truncation is needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable (μ : Fin N → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
lemma ind_coords :
    iIndepFun (fun i (z : Fin N → E) => z i) (Measure.pi μ) := by
  have h := iIndepFun_pi (μ := μ) (X := fun _ => (id : E → E))
    (fun _ => aemeasurable_id)
  simpa using h

lemma mp_pair {i k : Fin N} (hik : i ≠ k) :
    MeasurePreserving (fun z : Fin N → E => (z i, z k)) (Measure.pi μ)
      ((μ i).prod (μ k)) :=
  ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply k),
    KineticRiesz.Impl.LemMom.map_pair _ (fun i (z : Fin N → E) => z i) μ
      (fun i => measurable_pi_apply i) (ind_coords μ)
      (fun i => (measurePreserving_eval μ i).map_eq) hik⟩

lemma mp_triple {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    MeasurePreserving (fun z : Fin N → E => (z i, (z j, z k))) (Measure.pi μ)
      ((μ i).prod ((μ j).prod (μ k))) := by
  have hind := (ind_coords μ).indepFun_prodMk (fun l => measurable_pi_apply l)
    j k i hij.symm hik.symm
  have hm1 : Measurable (fun z : Fin N → E => (z j, z k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable
    (measurable_pi_apply i).aemeasurable).1 hind
  have e1 : Measure.map (fun z : Fin N → E => (z j, z k)) (Measure.pi μ) =
      (μ j).prod (μ k) := (mp_pair μ hjk).map_eq
  have e2 : Measure.map (fun z : Fin N → E => z i) (Measure.pi μ) = μ i :=
    (measurePreserving_eval μ i).map_eq
  rw [e1, e2] at hmap
  have hmp1 : MeasurePreserving (fun z : Fin N → E => ((z j, z k), z i))
      (Measure.pi μ) (((μ j).prod (μ k)).prod (μ i)) :=
    ⟨hm1.prodMk (measurable_pi_apply i), hmap⟩
  exact Measure.measurePreserving_swap.comp hmp1

lemma ae_two {j k : Fin N} (hjk : j ≠ k) {Q : E × E → Prop} (h : ∀ᵐ q ∂((μ j).prod (μ k)), Q q) :
    ∀ᵐ z ∂(Measure.pi μ), Q (z j, z k) := by
  have hmp := mp_pair μ hjk (N := N)
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h


variable (G : Fin N → Fin N → Fin N → E → E → E → ℝ)
def Term (μ : Fin N → Measure E) (G : Fin N → Fin N → Fin N → E → E → E → ℝ)
    (p : ℝ) (B : ℝ≥0∞) (i j k : Fin N) : Prop :=
  let H := G i j k
  let m := (μ i).prod ((μ j).prod (μ k))
  Integrable (fun r : E × E × E => H r.1 r.2.1 r.2.2) m ∧
  (∀ᵐ q ∂((μ j).prod (μ k)), ∫ x, H x q.1 q.2 ∂μ i = 0) ∧
  (∀ᵐ q ∂((μ i).prod (μ k)), ∫ y, H q.1 y q.2 ∂μ j = 0) ∧
  (∀ᵐ q ∂((μ i).prod (μ j)), ∫ z, H q.1 q.2 z ∂μ k = 0) ∧
  eLpNorm (fun r : E × E × E => H r.1 r.2.1 r.2.2) (ENNReal.ofReal p) m ≤ B

lemma sections (μ ν ρ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (G : E → E → E → ℝ) (hG : Integrable (fun r : E × E × E => G r.1 r.2.1 r.2.2) (μ.prod (ν.prod ρ))) :
    (∀ᵐ q ∂(ν.prod ρ), Integrable (fun x => G x q.1 q.2) μ) ∧
    (∀ᵐ q ∂(μ.prod ρ), Integrable (fun y => G q.1 y q.2) ν) ∧
    (∀ᵐ q ∂(μ.prod ν), Integrable (fun z => G q.1 q.2 z) ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmp : MeasurePreserving (Prod.swap : (E × E) × E → E × (E × E)) ((ν.prod ρ).prod μ)
        (μ.prod (ν.prod ρ)) := Measure.measurePreserving_swap
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae
  · have hmp : MeasurePreserving (fun w : (E × E) × E => (w.1.1, (w.2, w.1.2)))
        ((μ.prod ρ).prod ν) (μ.prod (ν.prod ρ)) := by
      have h1 := ((MeasurePreserving.id μ).prod
        (Measure.measurePreserving_swap (μ := ρ) (ν := ν))).comp (measurePreserving_prodAssoc μ ρ ν)
      convert h1 using 1
      funext w; rfl
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae
  · have hmp : MeasurePreserving (fun w : (E × E) × E => (w.1.1, (w.1.2, w.2)))
        ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
      convert measurePreserving_prodAssoc μ ν ρ using 1
      funext w; rfl
    exact (hmp.integrable_comp_of_integrable hG).prod_right_ae


end KineticRiesz.Pro.Class.Triple
