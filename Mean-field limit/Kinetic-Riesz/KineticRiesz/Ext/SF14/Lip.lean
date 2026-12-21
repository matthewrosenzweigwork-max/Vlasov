module
public import KineticRiesz.Ext.SF14.Variation
public import KineticRiesz.Impl.LaneC.LemPairRow8
public import KineticRiesz.Frozen.Shared.densMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

theorem Window.timed_lip (W : Window K χ f Z L t h)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ u ∈ Icc (start t h) (t:ℝ), |g u| ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ M * ‖y' - y‖) :
    ∃ A : ℝ≥0, LipschitzWith A (Function.uncurry (timed K χ Z r h t g)) := by
  let E := Real.exp (max 1 ((L : ℝ) + 2 * ((0:ℝ≥0):ℝ)) * ((t:ℝ) - start t h))
  have hE : 0 < E := Real.exp_pos _
  refine ⟨⟨M * (2*E) * |(t:ℝ) - start t h|,by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro z' z
  rw [dist_eq_norm,dist_eq_norm]
  change ‖timed K χ Z r h t g z'.1 z'.2 - timed K χ Z r h t g z.1 z.2‖ ≤ _
  unfold timed
  rw [← intervalIntegral.integral_sub (W.timed_ii hK2 hr hg _ _) (W.timed_ii hK2 hr hg _ _)]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * (2*E) * ‖z'-z‖) ?_) (le_of_eq ?_)
  · rw [uIoc_of_le (start_le t W.pos)]
    intro u hu
    have hu' := Ioc_subset_Icc_self hu
    have hp := (pairPath_lip (fun u hu => W.force u (Ioc_subset_Icc_self hu))
      (zero_lip W.cut K) (le_refl 2) W.path hu').dist_le_mul z' z
    simp only [dist_eq_norm] at hp
    change ‖P Z t z' u - P Z t z u‖ ≤ E * ‖z'-z‖ at hp
    have h1 : ‖(P Z t z' u).1.1 - (P Z t z u).1.1‖ ≤ E * ‖z'-z‖ :=
      (norm_fst_le ((P Z t z' u).1 - (P Z t z u).1)).trans
        ((norm_fst_le (P Z t z' u - P Z t z u)).trans hp)
    have h2 : ‖(P Z t z' u).2.1 - (P Z t z u).2.1‖ ≤ E * ‖z'-z‖ :=
      (norm_fst_le ((P Z t z' u).2 - (P Z t z u).2)).trans
        ((norm_snd_le (P Z t z' u - P Z t z u)).trans hp)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,kernel_eq,kernel_eq]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hg' u hu')) ?_
    refine le_trans (hM _ _) ?_
    rw [mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hM0
    unfold rel
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  · change _ = M * (2*E) * |(t:ℝ) - start t h| * ‖z'-z‖
    ring

#print axioms Window.timed_lip
end KineticRiesz.Pro.SF
