module
public import KineticRiesz.Pro.ClassFirst
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {T r : ℝ}


def accum (D : ℝ → X → ℝ) (t : ℝ) (z : X) := ∫ u in Ioc (0:ℝ) t, D u z

theorem accum_meas {D : ℝ → X → ℝ}
    (hm : Measurable (fun p : X × ℝ => D p.2 p.1)) :
    Measurable (fun p : X × ℝ => accum D p.2 p.1) := by
  let S := {q : (X × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have h := ((hm.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hS).stronglyMeasurable
  convert (h.integral_prod_right' (ν := volume)).measurable using 1
  funext p
  unfold accum
  rw [← integral_indicator measurableSet_Ioc]
  rfl

theorem rate_int {D : ℝ → X → ℝ} {M : ℝ}
    (hm : Measurable (fun p : X × ℝ => D p.2 p.1))
    (hb : ∀ t z, |D t z| ≤ M) (z : X) (a b : ℝ) :
    IntervalIntegrable (fun t => D t z) volume a b := by
  have hd : Measurable (fun t => D t z) := hm.comp (measurable_const.prodMk measurable_id)
  refine (intervalIntegrable_const (c := M)).mono_fun' hd.aestronglyMeasurable.restrict ?_
  exact ae_of_all _ fun t => hb t z

theorem accum_eq {t : ℝ} (ht : 0 ≤ t) (D : ℝ → X → ℝ) (z : X) :
    accum D t z = ∫ u in (0:ℝ)..t, D u z :=
  (intervalIntegral.integral_of_le ht).symm

theorem first_freeze (hT : 0 ≤ T) (B : Set (ℝ × X)) (hc : IsClosed B)
    {D : ℝ → X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : Measurable (fun p : X × ℝ => D p.2 p.1))
    (hb : ∀ t z, 0 ≤ D t z ∧ D t z ≤ M) (r : ℝ) :
    ∃ (σ : X → ℝ) (D' : ℝ → X → ℝ),
      Measurable σ ∧ (∀ z, 0 ≤ σ z) ∧
      Measurable (fun p : X × ℝ => D' p.2 p.1) ∧
      (∀ z, IntervalIntegrable (fun t => D' t z) volume 0 T) ∧
      (∀ z, ∀ t ∈ Icc 0 T, σ z ≤ t → D' t z = 0 ∧ 0 ≤ accum D' t z) ∧
      (∀ z, ∀ t ∈ Icc 0 T, t < σ z → (t,z) ∉ B ∧ D' t z = D t z ∧ accum D' t z < r) ∧
      ∀ z, σ z ≤ T → (σ z,z) ∈ B ∨ r ≤ accum D' T z := by
  have hi := rate_int hm (M := M) (fun t z => by rw [abs_of_nonneg (hb t z).1]; exact (hb t z).2)
  have hcont (z) : ContinuousOn (fun t => accum D t z) (Icc 0 T) :=
    (intervalIntegral.continuous_primitive (hi z) 0).continuousOn.congr
      (fun t ht => accum_eq ht.1 D z)
  have hmono (z) : MonotoneOn (fun t => accum D t z) (Icc 0 T) := by
    intro a ha b hb' hab
    simp only
    rw [accum_eq ha.1,accum_eq hb'.1]
    exact intervalIntegral.integral_mono_interval le_rfl ha.1 hab
      (ae_of_all _ fun t => (hb t z).1) (hi z 0 b)
  obtain ⟨σ,hσ,h0,hpre,hex⟩ := first_time hT B hc (accum D) hcont hmono
    (fun _ => (accum_meas hm).comp (measurable_id.prodMk measurable_const)) r
  let D' := fun t z => if t < σ z then D t z else 0
  have hm' : Measurable (fun p : X × ℝ => D' p.2 p.1) :=
    hm.ite (measurableSet_lt measurable_snd (hσ.comp measurable_fst)) measurable_const
  have hb' (t z) : 0 ≤ D' t z ∧ D' t z ≤ M := by
    unfold D'
    split
    · exact hb _ _
    · exact ⟨le_rfl,hM⟩
  have hi' := rate_int hm' (M := M) (fun t z => by
    rw [abs_of_nonneg (hb' t z).1]; exact (hb' t z).2)
  have heq (z) (t) (ht : t ≤ σ z) : accum D' t z = accum D t z := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ σ z from by simp [ae_iff]] with u hu h
    exact ite_eq_left (lt_of_le_of_ne (h.2.trans ht) hu)
  refine ⟨σ,D',hσ,h0,hm',fun z => hi' z 0 T,fun z t _ ht => ?_,fun z t ht hs => ?_,fun z hz => ?_⟩
  · exact ⟨ite_eq_right (not_lt.mpr ht),integral_nonneg fun u => (hb' u z).1⟩
  · exact ⟨(hpre z t ht hs).1,ite_eq_left hs,
      (heq z t hs.le).trans_lt (hpre z t ht hs).2⟩
  · refine (hex z hz).imp_right fun h => h.trans ?_
    rw [← heq z (σ z) le_rfl,accum_eq (h0 z),accum_eq hT]
    exact intervalIntegral.integral_mono_interval le_rfl (h0 z) hz
      (ae_of_all _ fun t => (hb' t z).1) (hi' z 0 T)

end KineticRiesz.Pro.Class
