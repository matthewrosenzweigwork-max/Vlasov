module

public import KineticRiesz.Pro.ThMainTransport
public import KineticRiesz.Pro.ThMainPosition
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

theorem compact_energy (hs : 0 ≤ s) (hR : 0 < R)
    {Z : Config d N} (hx : ∀ i, ‖Z i‖ ≤ R) (E : ℝ) :
    modEnergy s Z ≤ |particleEnergy s Z - E| + (E + 2*R) := by
  have hpot (p : Fin N × Fin N) : max 0 (rieszPotential s ((Z p.1).1 - (Z p.2).1)) -
      rieszPotential s ((Z p.1).1 - (Z p.2).1) ≤ 2*R := by
    have h := potential_change_le hs (0:Pos d) ((Z p.1).1 - (Z p.2).1)
    have hz : rieszPotential (d:=d) s 0 = 0 := by
      unfold rieszPotential
      split_ifs with h
      · simp
      · rw [norm_zero, Real.zero_rpow (neg_ne_zero.2 h), zero_div]
    rw [hz, max_self,zero_add, sub_zero] at h
    rw [sub_le_iff_le_add]
    refine max_le ?_ (le_add_of_nonneg_left (by positivity))
    have hb := (norm_sub_le (Z p.1).1 (Z p.2).1).trans
      (add_le_add ((norm_fst_le _).trans (hx p.1)) ((norm_fst_le _).trans (hx p.2)))
    linarith
  have hh : modEnergy s Z - particleEnergy s Z ≤ 2*R := by
    unfold modEnergy particleEnergy
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpot p)
      (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans ?_
    have hb : (∑ _p ∈ pairs N, 2*R) ≤ (N:ℝ)^2*(2*R) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (pairs N))
        (fun _ _ _ => show 0 ≤ 2*R by positivity)).trans ?_
      simp [sq]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans
      (by
        by_cases hn : N = 0
        · simp [hn,hR.le]
        · rw [inv_mul_cancel_left₀ (by positivity : (N:ℝ)^2 ≠ 0)])
  linarith only [hh,le_abs_self (particleEnergy s Z - E)]

def discrepancy (s T : ℝ) (Φ : ℝ → Phase d → Phase d) (Z : Config d N) (t : Icc (0:ℝ) T) :=
  (N : ℝ)⁻¹ * ∑ i,
      (‖(particlePath (odeField s 1) T Z t i).1 - (Φ t (Z i)).1‖ ^ 2
        + ‖(particlePath (odeField s 1) T Z t i).2 - (Φ t (Z i)).2‖ ^ 2)


theorem track_ineq {D : Measure (Config d N)} [IsProbabilityMeasure D]
    {B C E : ℝ} (hB : 0 ≤ B) {A : Set (Config d N)} (hA : MeasurableSet A)
    (h : ∀ᵐ Z ∂D, ∀ t : Icc (0:ℝ) T,
      discrepancy s T Φ Z t ≤ B*|particleEnergy s Z - E| + ε + A.indicator (fun _ => C) Z) :
    track s T Φ D ≤
      ENNReal.ofReal B * error s E D + ENNReal.ofReal ε + ENNReal.ofReal C * D A := by
  let I := A.indicator (fun _ => ENNReal.ofReal C)
  have hI : Measurable I := measurable_const.indicator hA
  have he : ∫⁻ Z, I Z ∂D = ENNReal.ofReal C * D A := by
    rw [show I = A.indicator (fun _ => ENNReal.ofReal C) from rfl, lintegral_indicator hA,
      setLIntegral_const]
  have hε : ∫⁻ _Z, ENNReal.ofReal ε ∂D = ENNReal.ofReal ε := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [← he, ← hε, error, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ measurable_const, ← lintegral_add_right _ hI]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with Z hZ
  refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (hZ t)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans ?_) ?_)
  · rw [ENNReal.ofReal_mul hB]
  · by_cases h : Z ∈ A <;> simp [I,h]

#print axioms track_ineq

