module
public import KineticRiesz.Ext.KRDJFlow.Products
public import KineticRiesz.Ext.KRDJ.Slice

/-! The weak-star bound at fixed times propagates through the exact
complex terminal data in the frozen multitime extension. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config


private theorem carry_bound {m : ℕ} (B : Fin m → ℝ) (C : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ B j) (hend : C m = 1)
    (hstep : ∀ j : Fin m, C j.val ≤ B j * C (j.val + 1)) :
    C 0 ≤ ∏ j, B j := by
  induction m generalizing C with
  | zero => simpa using hend.le
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have htail := ih (fun j => B j.succ) (fun k => C (k+1)) (fun j => hb j.succ) hend
      (fun j => hstep j.succ)
    exact (hstep 0).trans (mul_le_mul_of_nonneg_left htail (hb 0))

theorem backward_bound {K : Pos d → Pos d}
    {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ} (hmono : StrictMono t) (ht : ∀ j, 0 ≤ t j)
    (h : Fin m → BoundedContinuousFunction (Config d N) ℂ)
    {Φ : Fin m → ℝ → Config d N → ℂ}
    (hΦ : ∀ j : Fin m, IsBackwardWeakSol K (t j)
      (fun Z => if hj : (j : ℕ) + 1 < m then h j Z * Φ ⟨(j : ℕ) + 1, hj⟩ (t j) Z else h j Z)
      (Φ j))
    {B : Fin m → ℝ} (hb : ∀ j z, ‖h j z‖ ≤ B j) :
    ∀ᵐ z ∂(volume : Measure (Config d N)), ‖Φ ⟨0,hm⟩ 0 z‖ ≤ ∏ j, B j := by
  let j₀ : Fin m := ⟨0,hm⟩
  let g := fun (j : Fin m) (Z : Config d N) =>
    if hj : (j:ℕ)+1 < m then h j Z * Φ ⟨(j:ℕ)+1,hj⟩ (t j) Z else h j Z
  let C := fun n : ℕ => if hn : n < m then (eLpNorm (g ⟨n,hn⟩) ∞ volume).toReal else 1
  have hB (j : Fin m) : 0 ≤ B j := (norm_nonneg _).trans (hb j 0)
  have hC (n : ℕ) : 0 ≤ C n := by unfold C; split <;> positivity
  have hstep : ∀ j : Fin m, C j.val ≤ B j * C (j.val+1) := by
    intro j
    have hpt : ∀ᵐ z ∂(volume : Measure (Config d N)), ‖g j z‖ ≤ B j * C (j.val+1) := by
      by_cases hj : (j:ℕ)+1 < m
      · let k : Fin m := ⟨(j:ℕ)+1,hj⟩
        have hlt : j < k := Fin.lt_def.mpr (Nat.lt_succ_self _)
        filter_upwards [slice_bound (hΦ k) (hmono hlt).le] with z hz
        simp only [g,C,dite_eq_left hj,norm_mul]
        exact mul_le_mul (hb j z) hz (norm_nonneg _) (hB j)
      · exact Eventually.of_forall fun z => by simpa [g, C, hj] using hb j z
    have he : eLpNorm (g j) ∞ volume ≤ ENNReal.ofReal (B j * C (j.val+1)) := by
      rw [eLpNorm_exponent_top (show AEStronglyMeasurable (g j) volume from (hΦ j).1.1)]
      exact eLpNormEssSup_le_of_ae_bound hpt
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (mul_nonneg (hB j) (hC _))] at hle
    simpa only [C,dite_eq_left j.isLt] using hle
  have htotal := carry_bound B C hB (by simp [C]) hstep
  have hstart : C 0 = (eLpNorm (g j₀) ∞ volume).toReal := by
    simp only [C, dite_eq_left (show 0 < m from hm), j₀]
  rw [hstart] at htotal
  filter_upwards [slice_bound (hΦ j₀) (ht j₀)] with z hz
  exact hz.trans htotal

#print axioms backward_bound
end KineticRiesz.Pro.DJ
