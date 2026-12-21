module
public import KineticRiesz.Ext.KRTag.Velocity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.Holtsmark.LinearVolterra
/-! With the primitive U of an impulse prescribed, solve for position
and the continuous part of the velocity. The initial path is (U,0). -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d : ℕ} {T : ℝ≥0} {L : ℝ}
local notation "I" => Icc (0:ℝ) T
variable {A : ℝ → Pos d →L[ℝ] Pos d}

def tagField (A : ℝ → Pos d →L[ℝ] Pos d) (s : ℝ) (Y : Phase d) : Phase d := (Y.2,A s Y.1)
def tagInput (U : C(I,Pos d)) (s : ℝ) : Phase d := (U (clampT T s),0)

lemma tagField_bound (hb : ∀ s, ‖A s‖ ≤ L) (s : ℝ) (Y : Phase d) :
    ‖tagField A s Y‖ ≤ max 1 L * ‖Y‖ := by
  have h₁ : ‖Y.1‖ ≤ ‖Y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖Y.2‖ ≤ ‖Y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  unfold tagField
  rw [Prod.norm_def]
  exact max_le (h₂.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    (((A s).le_opNorm _).trans (mul_le_mul ((hb s).trans (le_max_right _ _)) h₁
      (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))))

lemma tagField_lip (hb : ∀ s, ‖A s‖ ≤ L) (s : ℝ) (Y Z : Phase d) :
    ‖tagField A s Y - tagField A s Z‖ ≤ max 1 L * ‖Y-Z‖ := by
  have h : tagField A s Y - tagField A s Z = tagField A s (Y-Z) := by
    exact Prod.ext rfl (map_sub (A s) Y.1 Z.1).symm
  rw [h]
  exact tagField_bound hb s _

lemma tagField_int (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L) : PathInt (tagField A) := by
  intro y hy a b
  refine intervalIntegrable_of_meas_le (φ := fun s => max 1 L * ‖y s‖) ?_
    (continuous_const.mul hy.norm) (fun s => tagField_bound hb s _) a b
  exact hy.snd.measurable.prodMk (measurable_clm_apply_gen hm hy.fst.measurable)

lemma tagInput_cont (U : C(I,Pos d)) : Continuous (tagInput U) :=
  (U.continuous.comp (show Continuous (clampT T) from continuous_projIcc (h := T.2))).prodMk
    continuous_const

theorem raw_exists (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L) (U : C(I,Pos d)) :
    ∃ Y : ℝ → Phase d, (∀ t ∈ I, Tendsto (fun n => picardIter (tagField A) (tagInput U) n t)
      atTop (𝓝 (Y t))) ∧ ContinuousOn Y I ∧
      ∀ t ∈ I, Y t = tagInput U t + ∫ s in (0:ℝ)..t, tagField A s (Y s) :=
  exists_volterra_solution_car (show 0 ≤ max 1 L from le_trans zero_le_one (le_max_left _ _))
    T.2 (tagInput_cont U).continuousOn (tagField_int hm hb) (tagField_lip hb)

def raw (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L) (U : C(I,Pos d)) : ℝ → Phase d :=
  (raw_exists hm hb U).choose

variable (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L)

theorem raw_cont (U : C(I,Pos d)) : ContinuousOn (raw hm hb U) I :=
  (raw_exists hm hb U).choose_spec.2.1

theorem raw_eq (U : C(I,Pos d)) (t : ℝ) (ht : t ∈ I) :
    raw hm hb U t = tagInput U t + ∫ s in (0:ℝ)..t, tagField A s (raw hm hb U s) :=
  (raw_exists hm hb U).choose_spec.2.2 t ht

lemma raw_int (U : C(I,Pos d)) (t : ℝ) (ht : t ∈ I) :
    IntervalIntegrable (fun s => tagField A s (raw hm hb U s)) volume 0 t :=
  (tagField_int hm hb).cOn T.2 (raw_cont hm hb U) ht

theorem raw_bound (U : C(I,Pos d)) (t : ℝ) (ht : t ∈ I) :
    ‖raw hm hb U t‖ ≤ ‖U‖ * Real.exp (max 1 L * T) := by
  have hL : 0 ≤ max 1 L := le_trans zero_le_one (le_max_left _ _)
  refine le_trans (gronwall_integral (A := ‖U‖) hL (raw_cont hm hb U).norm ?_ t ht)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 hL)) (norm_nonneg _))
  intro r hr
  have h₁ : ‖tagInput U r‖ ≤ ‖U‖ := by
    rw [tagInput,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact U.norm_coe_le_norm _
  have hc := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := r)
    (max 1 L) (fun s => ‖raw hm hb U s‖)
  have hi : IntervalIntegrable (fun s => ‖raw hm hb U s‖) volume 0 r :=
    ((raw_cont hm hb U).norm.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => tagField A s (raw hm hb U s))
    hr.1 (Eventually.of_forall fun s _ => tagField_bound hb s (raw hm hb U s))
    (hi.const_mul (max 1 L))
  rw [hc] at h₂
  conv_lhs => rw [raw_eq hm hb U r hr]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

#print axioms raw_bound
end KineticRiesz.Pro.Tagged
