module

public import KineticRiesz.Pro.ThMainTransport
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

def avgPath (s T : ℝ) (Φ : ℝ → Phase d → Phase d) (Z : Config d N) :=
  (N:ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0:ℝ) T, edist
    (particlePath (odeField s 1) T Z t i) (Φ t (Z i))

def velAt (s T : ℝ) (Φ : ℝ → Phase d → Phase d) (Z : Config d N) (t : Icc (0:ℝ) T) :=
  vel (particlePath (odeField s 1) T Z t) (Φ t ∘ Z)

theorem sep_le_avg (hN : 0 < N) {Z : Config d N}
    (h : avgPath s T Φ Z < ENNReal.ofReal ε) (t : Icc (0:ℝ) T) :
    sep (particlePath (odeField s 1) T Z t) (Φ t ∘ Z) ≤ ε := by
  have hn : (0:ℝ) < N := by positivity
  apply le_of_not_gt
  intro hh
  apply h.not_ge
  refine (ENNReal.ofReal_le_ofReal hh.le).trans ?_
  unfold sep
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  refine mul_le_mul_right (Finset.sum_le_sum fun i _ => le_iSup_of_le t ?_) _
  rw [edist_dist, dist_eq_norm]
  exact le_rfl

theorem vel_perturb (hN : 0 < N) {X Y W : Config d N}
    (h : ∀ i, ‖W i-X i‖ ≤ ε) : vel Y W ≤ 2*vel Y X + 2*ε^2 := by
  have hn : (0:ℝ) < N := by positivity
  unfold vel
  rw [← mul_assoc, mul_comm 2 ((N:ℝ)⁻¹), mul_assoc,
    ← inv_mul_cancel_left₀ hn.ne' (2*ε^2), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, show (N:ℝ)*(2*ε^2) = ∑ _i : Fin N, 2*ε^2 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (Y i).2 (X i).2 (W i).2
  rw [norm_sub_rev (X i).2 (W i).2] at hh
  have hh' := hh.trans (add_le_add le_rfl ((norm_snd_le (W i-X i)).trans (h i)))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh' 2, sq_nonneg (‖(Y i).2 - (X i).2‖ - ε)]

theorem sep_perturb (hN : 0 < N) {X Y W : Config d N}
    (h : ∀ i, ‖W i-X i‖ ≤ ε) : sep Y X ≤ sep Y W + ε := by
  have hn : (0:ℝ) < N := by positivity
  unfold sep
  rw [← inv_mul_cancel_left₀ hn.ne' ε, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (N:ℝ)*ε = ∑ _i : Fin N, ε by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (norm_sub_le_norm_sub_add_norm_sub _ (W i) _).trans
    (add_le_add le_rfl (h i))


theorem vel_good (hs : 0 ≤ s) (hR : 0 < R)
    (hr : 0 < r) (hrL : r ≤ 2*R) {t u : Icc (0:ℝ) T} {Z : Config d N}
    (hN : 0 < N) (hZ : NoCollision Z)
    (hx : ∀ i, ‖Φ t (Z i)‖ ≤ R)
    {δ E : ℝ} (hclose : ∀ i, ‖Φ u (Z i) - Φ t (Z i)‖ ≤ δ)
    (hδ : 4*(2*R + 4*r^(-s-1))*δ + 2*δ^2 ≤ ε)
    (ha : avgPath s T Φ Z < ENNReal.ofReal δ)
    (he : E - ε ≤ trEnergy s r (2*R) (Φ t ∘ Z)) :
    velAt s T Φ Z u ≤ 4 * |particleEnergy s Z - E| + 5 * ε := by
  let X := Φ t ∘ Z
  let W := Φ u ∘ Z
  let Y := particlePath (odeField s 1) T Z u
  have hc : ∀ i, ‖W i - X i‖ ≤ δ := hclose
  have hsep : sep Y X ≤ δ + δ := (sep_perturb hN hc).trans (add_le_add (sep_le_avg hN ha u) le_rfl)
  have hvel := vel_energy hs hr hrL hR.le le_rfl hN (X := X) hx (energy_path hs hN hZ u).1
  rw [(energy_path hs hN hZ u).2] at hvel
  refine (vel_perturb (Y:=Y) hN hc).trans ?_
  have hh := mul_le_mul_of_nonneg_left hsep (show 0 ≤ 2*R + 4*r^(-s-1) by positivity)
  change vel Y X ≤ 2*(particleEnergy s Z - trEnergy s r (2*R) X) +
    (2*R + 4*r^(-s-1))*sep Y X at hvel
  change E - ε ≤ trEnergy s r (2*R) X at he
  linarith only [hvel, hh, hδ, he, le_abs_self (particleEnergy s Z - E)]

#print axioms vel_good

