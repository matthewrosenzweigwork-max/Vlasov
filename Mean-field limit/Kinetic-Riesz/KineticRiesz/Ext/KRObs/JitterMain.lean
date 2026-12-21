module
public import KineticRiesz.Ext.KRObs.Noise
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

theorem section_mass {s : Set (Active d)} {S : Set (Inp d)} (hs : MeasurableSet s)
    (hS : MeasurableSet S) {a : ℝ≥0∞} (h : ∀ p ∈ s, a ≤ volN d (Prod.mk p ⁻¹' S)) :
    volume s * a ≤ (volume.prod (volN d)) S := by
  rw [Measure.prod_apply hS, mul_comm, ←setLIntegral_const]
  refine (lintegral_mono_ae ((ae_restrict_mem hs).mono h)).trans ?_
  exact setLIntegral_le_lintegral _ _

theorem jitter_volume (hd : 2 ≤ d) (V : Bool) (I : Finset (Fin d))
    {K : Set (Active d)} (hK : IsCompact K)
    (hax : ∀ p ∈ K, axial p.2 ∧ signOK (broken 1 p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h u : ℝ}, 0 < h → h ≤ 1 → 0 < u → u / side V h ≤ 1 →
    ∀ {s : Set (Active d)} {t : Set (Duo d)}, MeasurableSet s → MeasurableSet t →
    (scaleA h '' s ⊆ K) →
    (∀ p ∈ s, ∀ y : Duo d,
      observe V I u (scaleZ h y) = observe V I u (broken h (scaleA h p)) →
      dist (scaleZ h y) (broken h (scaleA h p)) ≤ (d+1) * (u/side V h) → y ∈ t) →
    volume s * (ENNReal.ofReal (u/side V h))^(d-1) ≤ ENNReal.ofReal C * volume t := by
  let j : Fin d := ⟨d-1,by omega⟩
  have hj : j.val = d - 1 := rfl
  obtain ⟨C,hC,H⟩ := joint_bound V I hj (hK.image continuous_snd)
    (by rintro _ ⟨p,hp,rfl⟩;exact (hax _ hp).1)
  refine ⟨C,hC,?_⟩
  intro h u hh hh' hu ha s t hs ht hsK ht'
  let S := (s ×ˢ closedBall (0:Noise d) 1) ∩ (joint V I j ⁻¹' (t ×ˢ Ico 0 1))
  have hS : MeasurableSet S := (hs.prod measurableSet_closedBall).inter
    ((cont_joint V I j).measurable (ht.prod measurableSet_Ico))
  refine (section_mass hs hS ?_).trans (H S t ?_ ?_)
  · intro p hp
    rw [← box_mass V I u h (broken 1 p) hj]
    apply measure_mono
    intro r hr
    have hsg : signOK (broken 1 p) := (hax _ (hsK ⟨p,hp,rfl⟩)).2
    refine ⟨⟨hp,mem_closedBall_zero_iff.mpr (box_unit hu hh hr ha)⟩,
      ht' p hp (broken 1 p + kick V I r) ?_ ?_,box_axis hr hj⟩
    · rw [←scale_broken]
      exact box_observed hu hh hr hsg
    rw [←scale_broken]
    exact box_dist hu hh hh' hr
  · intro x hx
    exact ⟨⟨scaleA h x.1,hsK ⟨x.1,hx.1.1,rfl⟩,rfl⟩,mem_closedBall_zero_iff.mp hx.1.2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2
end KRObs
