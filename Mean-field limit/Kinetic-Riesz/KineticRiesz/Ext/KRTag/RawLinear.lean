module
public import KineticRiesz.Ext.KRTag.Raw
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
    (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L)

theorem raw_unique (U : C(I,Pos d)) (Y : ℝ → Phase d) (hY : ContinuousOn Y I)
    (he : ∀ t ∈ I, Y t = tagInput U t + ∫ s in (0:ℝ)..t, tagField A s (Y s)) :
    ∀ t ∈ I, raw hm hb U t = Y t :=
  volterra_unique_car (a := tagInput U)
    (show 0 ≤ max 1 L from le_trans zero_le_one (le_max_left _ _)) T.2
    (tagField_int hm hb) (tagField_lip hb) (raw_cont hm hb U) hY (raw_eq hm hb U) he

lemma raw_add (U W : C(I,Pos d)) :
    ∀ t ∈ I, raw hm hb (U+W) t = raw hm hb U t + raw hm hb W t := by
  refine raw_unique hm hb (U+W) (fun s => raw hm hb U s + raw hm hb W s)
    ((raw_cont hm hb U).add (raw_cont hm hb W)) ?_
  intro t ht
  have h₁ (s : ℝ) (y z : Phase d) :
      tagField A s (y+z) = tagField A s y + tagField A s z := by
    exact Prod.ext rfl (map_add (A s) y.1 z.1)
  have h₂ : tagInput (U+W) t = tagInput U t + tagInput W t := by
    exact Prod.ext rfl (zero_add (0:Pos d)).symm
  simp_rw [h₁,h₂]
  rw [raw_eq hm hb U t ht,raw_eq hm hb W t ht,intervalIntegral.integral_add
    (raw_int hm hb U t ht) (raw_int hm hb W t ht)]
  abel

lemma raw_smul (c : ℝ) (U : C(I,Pos d)) :
    ∀ t ∈ I, raw hm hb (c • U) t = c • raw hm hb U t := by
  refine raw_unique hm hb (c • U) (fun s => c • raw hm hb U s)
    ((raw_cont hm hb U).const_smul c) ?_
  intro t ht
  have h₁ (s : ℝ) (y : Phase d) :
      tagField A s (c • y) = c • tagField A s y := by
    exact Prod.ext rfl (map_smul (A s) c y.1)
  have h₂ : tagInput (c • U) t = c • tagInput U t :=
    Prod.ext rfl (smul_zero c).symm
  simp_rw [h₁,h₂]
  rw [raw_eq hm hb U t ht,intervalIntegral.integral_smul,smul_add]

def rawPath (U : C(I,Pos d)) : C(I,Phase d) :=
  ⟨fun t => raw hm hb U t, continuousOn_iff_continuous_domRestrict.mp (raw_cont hm hb U)⟩

theorem rawPath_bound (U : C(I,Pos d)) :
    ‖rawPath hm hb U‖ ≤ Real.exp (max 1 L * T) * ‖U‖ := by
  rw [mul_comm]
  exact ((rawPath hm hb U).norm_le (by positivity)).mpr fun t => raw_bound hm hb U t t.2

def rawL (T : ℝ≥0) : C(Icc (0:ℝ) T,Pos d) →L[ℝ] C(Icc (0:ℝ) T, Phase d) :=
  let F : C(Icc (0:ℝ) T, Pos d) →ₗ[ℝ] C(Icc (0:ℝ) T, Phase d) := {
    toFun := rawPath hm hb
    map_add' := fun U W => ContinuousMap.ext fun t => raw_add hm hb U W t t.2
    map_smul' := fun c U => ContinuousMap.ext fun t => raw_smul hm hb c U t t.2
  }
  F.mkContinuous (Real.exp (max 1 L * T)) (rawPath_bound hm hb)

#print axioms rawL
end KineticRiesz.Pro.Tagged
