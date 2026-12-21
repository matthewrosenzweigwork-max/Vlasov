module
public import KineticRiesz.Ext.KRTag.Velocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The impulse in the tagged theorem has an L¹ coordinate and separate
observations. Only the L¹ coordinate enters the position primitive. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d m : ℕ} {T : ℝ≥0}
local notation "I" => Icc (0:ℝ) T
local notation "μ" => (volume.restrict I : Measure ℝ)
local notation "V" => VelSpace d T m

lemma short_mono (t : I) : (volume.restrict (Ι (0:ℝ) t) : Measure ℝ) ≤ μ := by
  rw [uIoc_of_le t.2.1]
  exact Measure.restrict_mono (show Ioc (0:ℝ) (t:ℝ) ⊆ Icc (0:ℝ) T from fun _ h => ⟨h.1.le,h.2.trans t.2.2⟩) le_rfl

lemma impulse_integrable (J : V) (t : I) :
    IntervalIntegrable (J.1 : ℝ → Pos d) volume 0 t := by
  rw [intervalIntegrable_iff]
  exact (L1.integrable_coeFn J.1).mono_measure (short_mono t)

def impulsePrim (J : V) : C(I, Pos d) where
  toFun t := ∫ u in (0:ℝ)..t, (J.1 : ℝ → Pos d) u
  continuous_toFun := by
    have hc := intervalIntegral.continuousOn_primitive_interval' (impulse_integrable J ⟨T,T.2,le_rfl⟩)
      (left_mem_uIcc (a := (0:ℝ)) (b := (T:ℝ)))
    change ContinuousOn (fun t => ∫ u in (0:ℝ)..t, (J.1 : ℝ → Pos d) u)
      (uIcc 0 (T:ℝ)) at hc
    rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at hc
    exact continuousOn_iff_continuous_domRestrict.mp hc

lemma impulsePrim_le (J : V) (t : I) : ‖impulsePrim J t‖ ≤ ‖J‖ := by
  have hm := short_mono t
  rw [uIoc_of_le t.2.1] at hm
  apply le_trans _ (show ‖J.1‖ ≤ ‖J‖ from by rw [Prod.norm_def]; exact le_max_left _ _)
  change ‖∫ u in (0:ℝ)..t, (J.1 : ℝ → Pos d) u‖ ≤ ‖J.1‖
  rw [intervalIntegral.integral_of_le t.2.1,L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure hm (Eventually.of_forall fun _ => norm_nonneg _)
      (L1.integrable_coeFn J.1).norm)

def impulsePrimL (d m : ℕ) (T : ℝ≥0) :
    VelSpace d T m →L[ℝ] C(Icc (0:ℝ) T, Pos d) :=
  let L : VelSpace d T m →ₗ[ℝ] C(Icc (0:ℝ) T, Pos d) := {
    toFun := impulsePrim
    map_add' := by
      intro J K
      ext t : 1
      change (∫ u in (0:ℝ)..t, ((J.1 + K.1) : Lp (Pos d) 1 _) u) =
        (∫ u in (0:ℝ)..t, J.1 u) + ∫ u in (0:ℝ)..t, K.1 u
      rw [← intervalIntegral.integral_add (impulse_integrable J t) (impulse_integrable K t)]
      exact intervalIntegral.integral_congr_ae_restrict
        ((Lp.coeFn_add J.1 K.1).filter_mono (ae_mono (short_mono t)))
    map_smul' := by
      intro c J
      ext t : 1
      change (∫ u in (0:ℝ)..t, ((c • J.1) : Lp (Pos d) 1 _) u) =
        c • ∫ u in (0:ℝ)..t, J.1 u
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr_ae_restrict
        ((Lp.coeFn_smul c J.1).filter_mono (ae_mono (short_mono t)))
  }
  L.mkContinuous 1 (fun J => by
    rw [one_mul]
    exact ((impulsePrim J).norm_le (norm_nonneg _)).mpr (impulsePrim_le J))

lemma impulsePrimL_apply (J : V) (t : I) :
    impulsePrimL d m T J t = ∫ u in (0:ℝ)..t, J.1 u := rfl

#print axioms impulsePrimL
end KineticRiesz.Pro.Tagged
