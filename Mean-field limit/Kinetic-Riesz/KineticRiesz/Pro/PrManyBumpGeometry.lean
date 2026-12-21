module
public import KineticRiesz.Pro.PrManyActualEnergy
public import KineticRiesz.Impl.LaneA.LemEstAxes
public import KineticRiesz.Impl.LaneF.EstBasic

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c u t : ℝ}

/-- The same compact positive-radius set works for all trimmed masses and all
chosen particle counts. No radius condition is imposed on the input law. -/
theorem bump_compact_radii (hq0 : 0 < q) (hb : BumpWith q hq c h μ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ z : Phase d, μ z ≠ 0 →
      ‖z‖ ≤ B ∧ ∀ j, δ ≤ planeRadius q hq j z.1 := by
  let K : Set (Phase d) := closure {z | 0 < h z}
  have hK : IsCompact K := hb.2.2.2.2.1
  have hKn : K.Nonempty := hb.2.2.2.1.mono subset_closure
  have hKa : ∀ z ∈ K, ∀ j, angMom q hq j z ≠ 0 := fun _ hz =>
    hb.2.2.2.2.2.1 hz
  have hn (z) (hz : z ∈ K) (j : Fin q) : 0 < planeRadius q hq j z.1 := by
    have hle := KineticRiesz.Impl.LaneA.LemEst.abs_angMom_le hq j z
    exact (mul_pos_iff_of_pos_right (norm_pos_iff.2 (fun he => by
      rw [he,norm_zero,mul_zero] at hle
      exact (not_le_of_gt (abs_pos.2 (hKa z hz j))) hle))).1
      ((abs_pos.2 (hKa z hz j)).trans_le hle)
  have hmin (j : Fin q) : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, r ≤ planeRadius q hq j z.1 := by
    obtain ⟨z,hz,hzmin⟩ := hK.exists_isMinOn hKn
      ((continuous_planeRadius q hq j).comp continuous_fst).continuousOn
    exact ⟨_,hn z hz j,fun y hy => hzmin hy⟩
  choose f hf hg using hmin
  have hfne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0,hq0⟩,Finset.mem_univ _⟩
  obtain ⟨j,hj,hjmin⟩ := Finset.exists_min_image Finset.univ f hfne
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Phase d)
  refine ⟨f j,max 1 R,hf j,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  have hpos : z ∈ K := subset_closure (bump_ne_zero_imp hb hz)
  refine ⟨?_,fun i => (hjmin i (Finset.mem_univ _)).trans (hg i z hpos)⟩
  exact (show ‖z‖ ≤ R by simpa [Metric.mem_closedBall] using hR hpos).trans (le_max_right _ _)

theorem trim_support_bound (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    {B δ : ℝ} (hB : ∀ z, μ z ≠ 0 → ‖z‖ ≤ B ∧ ∀ j, δ ≤ planeRadius q hq j z.1) :
    ∀ᵐ Z ∂prodLaw (trimmed μ u) n, ∀ i,
      ‖Z i‖ ≤ B ∧ ∀ j, δ ≤ planeRadius q hq j (Z i).1 := by
  let ν := densMeas (trimmed μ u)
  have hν : IsProbabilityMeasure ν := restore_densMeas_isProb (trimmed_spec hb hu ha).1
  have hν' : ∀ᵐ z ∂ν, ‖z‖ ≤ B ∧ ∀ j, δ ≤ planeRadius q hq j z.1 := by
    unfold ν densMeas
    rw [ae_withDensity_iff ((trimmed_spec hb hu ha).2.1.continuous.measurable.ennreal_ofReal)]
    exact ae_of_all _ fun z hz => hB z (hu.trans ((trimmed_spec hb hu ha).2.2.2.1 z
      (fun he => hz (by rw [he,ENNReal.ofReal_zero])))).ne'
  refine ae_all_iff.mpr fun i => ?_
  have hmap : (prodLaw (trimmed μ u) n).map (fun Z : Config d n => Z i) = ν := by
    rw [prodLaw]; exact (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  exact ae_of_ae_map (p := fun z : Phase d => ‖z‖ ≤ B ∧ ∀ j, δ ≤ planeRadius q hq j z.1)
    (measurable_pi_apply i).aemeasurable (by rw [hmap]; exact hν')

theorem jitter_vertex_norm (e : Fin N ≃ Vertex side) (U : Config d N) {f : Config d N → ℝ}
    (hS : ∀ i j, 0 < side i j) (hf : GoodNoise e t f) (ht : 0 < t) (hU : f U ≠ 0)
    {B : ℝ} (i : Fin n) (a : GridIdx (side i)) (z : Phase d) (hz : ‖z‖ ≤ B) :
    ‖vertexOf (hq := hq) e U i a z‖ ≤ B+2*t := by
  have hpad : pad (Module.finrank ℝ (Config d N)) ≤ 1 := by
    unfold pad
    rw [div_le_iff₀ (by positivity)]
    simp
  have hu (j : Fin N) : ‖U j‖ ≤ 2*t :=
    ((norm_le_pi_norm U j).trans (norm_le_gauge e hS U)).trans
      ((hf.2.2.2.2.1 U hU).le.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le))
  change ‖(KineticRiesz.Impl.LaneA.LemEst.phRot q hq (gridAngle a))
    (z+U (e.symm ⟨i,a⟩))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_add_le _ _).trans (add_le_add hz (hu _))

end KineticRiesz.Pro.PrMany
