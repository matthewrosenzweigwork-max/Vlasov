module
public import KineticRiesz.Impl.LaneA.WeakCharacteristics
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

theorem kernel_envelope (hs : 0 ≤ s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) :
    ∃ D : ℝ, boundedKernel s D K := by
  apply kernel_pair (C := max CK 0) hs (le_max_right _ _)
  · intro x hx
    exact hr.differentiableOn (by norm_num) x (by simpa using hx)
      |>.differentiableAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  · constructor
    · intro y hy hy'
      have h := (hk 0 (by simp)).1 y hy hy'
      simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro y hy
      have h := (hk 0 (by simp)).2 y hy
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
  · constructor
    · intro y hy hy'
      have h := (hk 1 (by simp)).1 y hy hy'
      rw [norm_iteratedFDeriv_one,Nat.cast_one,show 1+s+1 = s+2 by ring] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro y hy
      have h := (hk 1 (by simp)).2 y hy
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)

theorem force_represents {u : Z d → ℝ} (hm : Measurable K) (hu : Measurable u)
    (hu0 : ∀ z,0 ≤ u z)
    (hi : ∀ x, Integrable (fun z : Z d => u z • K (x-z.1))) (x : E d) :
    represents K (vlasovForce K u) ((density u).map Prod.fst) x := by
  have hk : Measurable (fun y => K (x-y)) := hm.comp (measurable_const.sub measurable_id)
  have ht : ∀ᵐ z : Z d, ENNReal.ofReal (u z) < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  constructor
  · rw [integrable_map_measure hk.aestronglyMeasurable measurable_fst.aemeasurable]
    unfold density
    rw [integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal ht]
    simpa only [ENNReal.toReal_ofReal (hu0 _),Function.comp_apply] using hi x
  · rw [integral_map measurable_fst.aemeasurable hk.aestronglyMeasurable]
    unfold density
    rw [integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal ht]
    simp only [ENNReal.toReal_ofReal (hu0 _)]
    rfl

end KineticRiesz.Impl.LaneA.WeakEnvelope
