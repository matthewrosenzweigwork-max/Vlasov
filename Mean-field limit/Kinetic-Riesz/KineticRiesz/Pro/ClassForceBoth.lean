module
public import KineticRiesz.Pro.ClassForceSingle
public import KineticRiesz.Impl.LaneA.LemEstPair
public import KineticRiesz.Pro.ClassSchurTwo
/-! Two-sided integrability for the untruncated angular force. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

noncomputable def reverseBound (d q : ℕ) (C Rr R M a r : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (m + (m + ENNReal.ofReal
    (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
        (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ (a * r) /
      (1 - (2 : ℝ) ^ (a * r - ((d - q : ℕ) : ℝ))))))

theorem reverseBound_ne_top (d q : ℕ) (C Rr R M a : ℝ) {r : ℝ} (hr : 1 ≤ r) {m : ℝ≥0∞} (hm : m ≠ ⊤) :
    reverseBound d q C Rr R M a r m ≠ ⊤ := by
  unfold reverseBound
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  · exact ENNReal.add_ne_top.2 ⟨hm, ENNReal.add_ne_top.2 ⟨hm, ENNReal.ofReal_ne_top⟩⟩

theorem exists_reverse_moment (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C Rr : ℝ, 0 ≤ C ∧ 0 ≤ Rr ∧ ∀ x ∈ K, (∀ j, δ ≤ planeRadius q hq j x) →
      ∀ (R M r : ℝ) (f : Phase d → ℝ), 0 ≤ M → Measurable f → (∀ z, f z ≤ M) →
      (∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) → (∀ z, f z ≠ 0 → z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1) →
      1 ≤ r → (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ) →
      ∫⁻ z, ENNReal.ofReal (‖angAvgForce s q hq z.1 x‖ ^ r) ∂(densMeas f) ≤
        reverseBound d q C Rr R M (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) r (densMeas f univ) := by
  obtain ⟨C0, hC0⟩ := gridJ_bound d q s hs0 hq hp K hK δ hδ
  obtain ⟨Rr, hRr0, hRr⟩ := exists_radius_bound q hq hK
  refine ⟨max C0 0, Rr, le_max_right _ _, hRr0, ?_⟩
  intro x hx hxδ R M r f hM hf hfM hfR hfK hr har
  have he : 0 ≤ orbitExcess d q s := by unfold orbitExcess; exact le_max_right _ _
  refine lintegral_kernel_rpow_le_of_pos q hq hp x hRr0 (hRr x hx) hM hf hfM hfR (le_max_right C0 0)
    (by positivity) hr har (fun y => angAvgForce s q hq y x) fun z hz hD => ?_
  obtain ⟨hzK, hzδ⟩ := hfK z hz
  have heq := KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq z.1 x
  have h := (hC0 z.1 hzK x hx hzδ hxδ (heq.symm ▸ hD)).2.2.1
  rw [heq] at h
  have ht := Real.rpow_nonneg (gridDist_nonneg q hq x z.1)
    (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))
  refine h.trans ?_
  exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) ht (le_max_right _ _)


#print axioms exists_reverse_moment
end KineticRiesz.Pro.Class.Triple
