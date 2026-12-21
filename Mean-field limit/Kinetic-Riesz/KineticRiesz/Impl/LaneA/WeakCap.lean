module
public import KineticRiesz.Impl.LaneA.WeakSheet
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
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

variable {R : ℝ} {e : Z d → Z d}

theorem length_weight (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) :
    ∃ A : ℝ, ∀ z, f₀ z ≤ A * w z := by
  obtain ⟨a,C,_,ha,_,hc,_,_⟩ := hf.2.2.2
  refine ⟨|C|,?_⟩
  intro z
  have h₀ := hw.1 z
  rcases le_or_gt (f₀ z) 0 with h|h
  · exact h.trans (by positivity)
  have h1 : a z ^ 2 ≤ 1 := by nlinarith [(ha z).1,(ha z).2]
  exact (hc z h).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) h₀.le) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) h1))

theorem sheet_upper [NeZero d] (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (e : Z d → Z d), MeasurePreserving e volume volume →
    ∀ R : ℝ, 1 ≤ R → (∀ z, ‖(e z).2-z.2‖ ≤ R-1) →
    ∀ S : Set (E d), MeasurableSet S →
    ((density f₀).map (fun z => (e z).1)) S ≤ ENNReal.ofReal (C * R^d) * volume S := by
  obtain ⟨A,hA⟩ := length_weight hw hf
  obtain ⟨D,hD,h⟩ := sheet_local hw hA
  let W := ∫⁻ y : Z d, ENNReal.ofReal (w y)
  have ht : W ≠ ⊤ := by
    unfold W
    rw [Measure.volume_eq_prod,lintegral_prod_symm' _ hw.2.1.continuous.measurable.ennreal_ofReal]
    exact lintegral_weight_ne_top hw
  let B := D * volume (ball (0 : E d) 1) * W
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hD measure_ball_lt_top.ne) ht
  refine ⟨max B.toReal 1,le_max_right _ _,?_⟩
  intro e he R hR hv S hs
  let A := (fun z => (e z).1) ⁻¹' S
  unfold density
  rw [Measure.map_apply he.measurable.fst hs,withDensity_apply _ (he.measurable.fst hs)]
  change (∫⁻ z in A, ENNReal.ofReal (f₀ z)) ≤ _
  have h0 : 0 ≤ R := zero_le_one.trans hR
  calc
    _ ≤ ∫⁻ z in A,D * ∫⁻ y,sheet w R (e z).2 y := lintegral_mono fun z => h R z _ (hv z)
    _ = D * (volume S * volume (ball (0 : E d) R) * W) := by
      rw [lintegral_const_mul' _ _ hD,sheet_interchange hw he S hs R]
    _ = ENNReal.ofReal (B.toReal * R^d) * volume S := by
      rw [Measure.addHaar_ball volume 0 h0,
        show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
      unfold B
      ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
       (le_max_left _ _) (by positivity))) le_rfl

theorem density_le {u : E d → ℝ} (hu : Measurable u)
    (hR : 0 ≤ R) (hb : ∀ S, MeasurableSet S → (ofRho u) S ≤ ENNReal.ofReal R * volume S) :
    ∀ᵐ x, u x ≤ R := by
  have h : (fun x => ENNReal.ofReal (u x)) ≤ᵐ[volume] fun _ => ENNReal.ofReal R := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hu.ennreal_ofReal
    intro S hs _
    rw [setLIntegral_const]
    exact (withDensity_apply _ hs).symm.le.trans (hb S hs)
  filter_upwards [h] with x hx using (ENNReal.ofReal_le_ofReal_iff hR).mp hx

end KineticRiesz.Impl.LaneA.WeakEnvelope
