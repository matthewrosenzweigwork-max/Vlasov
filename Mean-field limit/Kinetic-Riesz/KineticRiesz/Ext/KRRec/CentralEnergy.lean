module
public import KineticRiesz.Ext.KRRec.Potential
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


@[expose] def motionBase (s lam r V : ℝ) := V^2 + 2*lam*r^(-s)/s
@[expose] def motionTail (d : ℕ) (s lam R : ℝ) := 2 * lam * packK d s R / s
@[expose] def energyScale (d : ℕ) (s lam c r V R : ℝ) (N : ℕ) :=
  (N:ℝ) * (motionBase s lam r V + motionTail d s lam R * (N:ℝ)^(c*d-1)) / 2

lemma energyScale_eq (hN : 0 < N) (hr : 0 < r) (hℓ : 0 < ℓ) (hl : ℓ^s = (N:ℝ)⁻¹)
    (V lam c R : ℝ) :
    energyScale d s lam c r V R N =
      (N:ℝ) * (V^2/2) + lam / N / 2 *
        ((N:ℝ) * (2 * ((r*ℓ)^(-s)/s) + 2 * packK d s R * sepB c N ^ (-(d:ℝ)) / s)) := by
  have hp : 0 < (N:ℝ) := by positivity
  rw [energyScale,motionBase,motionTail,sepB,Real.mul_rpow hr.le hℓ.le,Real.rpow_neg hℓ.le,
    hl,inv_inv, ← Real.rpow_mul hp.le,neg_mul_neg, Real.rpow_sub hp,Real.rpow_one]
  field_simp
  ring

lemma energyScale_bound (H : Powers d s a b c η) (hD : IsFailData d s D)
    (ht : Traj.Params d n s lam h (sepB c (2*n)) R η r K (stepH (1/s) (2*n)) F L)
    (hn : 0 < 2*n)
    (hw : Realized D j s lam h (sepB c (2*n)) R r K (stepH (1/s) (2*n)) F U V X Q) :
    NoCollision (X Q) ∧ groupEnergy s (lam / (2*n:ℕ)) (X Q) ≤
      energyScale d s lam c r (r/2 + (D.ρP + U)) R (2*n) := by
  obtain ⟨hcore,W,x,hq,hx,he⟩ := hw
  have h0 : (0:ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr ht.hh.le,ht.hh.le⟩
  rw [he,energyScale_eq hn ht.hc ht.hl (H.hl _)]
  refine ⟨hx.hsol.2.1 _ h0,?_⟩
  have aux (C : ℝ) : ((2*n:ℕ):ℝ) * C = ∑ _i : Fin (2*n), C := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold groupEnergy
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by have := ht.hlam; positivity))
  · rw [aux]
    refine Finset.sum_le_sum fun k _ => ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (velocity_zero ht hq hx hcore hD k) 2) (by norm_num)
  · rw [aux]
    exact Finset.sum_le_sum (fun j _ => potential_row H.hs H.hsd ht.hB ht.hR ht.hc ht.hl
      (hx.htube 0 h0) j)

end KineticRiesz.Pro.Round.Recovery

