module
public import KineticRiesz.Pro.MainCKeptTime
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats


/-- Retain both signed cancellations before taking norms. Only the first
two of the resulting three terms need to be jointly measurable. -/
theorem second_time (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (D : Finset ℕ) (G R : ℕ → ℝ → Config d N → ℝ) (Y : ℕ → ℝ × Config d N → ℝ)
    (V : ℕ → ℝ → Config d N → ℝ≥0∞)
    (hG : ∀ n ∈ D, Measurable (fun p : ℝ × Config d N => G n (projIcc 0 (T:ℝ) T.2 p.1) p.2))
    (hR : ∀ n ∈ D, Measurable (fun p : ℝ × Config d N => R n (projIcc 0 (T:ℝ) T.2 p.1) p.2)) :
    let cost := fun U : ℝ → Config d N → ℝ≥0∞ =>
      ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N
    cost (fun t z => ∑ n ∈ D, (‖G n t z + material K (Y n) t z‖ₑ + V n t z)) ≤
      cost (fun t z => ∑ n ∈ D, ‖G n t z - R n t z‖ₑ) +
      (cost (fun t z => ∑ n ∈ D, ‖material K (Y n) t z + R n t z‖ₑ) +
       cost (fun t z => ∑ n ∈ D, V n t z)) := by
  intro cost
  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Continuous (fun p : ℝ × Config d N => (π p.1,p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  let P := fun t z => ∑ n ∈ D, ‖G n t z - R n t z‖ₑ
  let M := fun t z => ∑ n ∈ D, ‖material K (Y n) t z + R n t z‖ₑ
  let L := fun t z => ∑ n ∈ D, V n t z
  have hp : Measurable (fun p : ℝ × Config d N => P (π p.1) p.2) :=
    Finset.measurable_sum _ fun n hn => ((hG n hn).sub (hR n hn)).enorm
  have hm : Measurable (fun p : ℝ × Config d N => M (π p.1) p.2) := by
    refine Finset.measurable_sum _ fun n hn => ?_
    have hM : Measurable (fun p : ℝ × Config d N => material K (Y n) (π p.1) p.2) :=
      (measurable_fderiv_apply_field (Y n) (measurable_pairField ((N:ℝ)-1)⁻¹ hK2)).comp hπ.measurable
    exact (hM.add (hR n hn)).enorm
  unfold cost
  rw [← add_time_cost hsol hf₀ (U := M) hm L,
      ← add_time_cost hsol hf₀ (U := P) hp (fun t z => M t z + L t z)]
  refine lintegral_mono fun t => lintegral_mono fun z => ?_
  dsimp only [P,M,L]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← add_assoc]
  refine add_le_add_left ?_ _
  rw [show G n t z + material K (Y n) t z =
    G n t z - R n t z + (material K (Y n) t z + R n t z) by ring]
  exact enorm_add_le _ _
#print axioms second_time
end KineticRiesz.Pro.MainC
