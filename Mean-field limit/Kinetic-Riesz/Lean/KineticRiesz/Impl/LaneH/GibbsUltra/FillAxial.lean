module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillVelocity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory KineticRiesz KineticRiesz.LaneH Filter Topology Set
open scoped ENNReal

variable {d N : ℕ}

theorem lastCoord_eq_fin (hd : 0 < d) (z : Pos d) :
    lastCoord z = z ⟨d - 1, by omega⟩ := by
  let i : Fin d := ⟨d - 1, by omega⟩
  unfold lastCoord
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hji
    have hval : j.val ≠ d - 1 := fun h => hji (Fin.ext h)
    rw [ite_eq_right hval]
  · simp

theorem abs_axialDiff_le_dist (hd : 0 < d) (x y : Pos d) :
    |lastCoord x - lastCoord y| ≤ ‖x-y‖ := by
  let i : Fin d := ⟨d - 1, by omega⟩
  rw [lastCoord_eq_fin hd x,lastCoord_eq_fin hd y]
  have h := PiLp.norm_apply_le (x-y) i
  simpa only [Real.norm_eq_abs,WithLp.ofLp_sub,Pi.sub_apply] using h

theorem partner_potential_le_axial (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {x y : Pos d} (h : r ≤ |lastCoord x - lastCoord y|) :
    rieszPotential s (x - y) ≤ r ^ (-s) / s := by
  rw [rieszPotential,ite_eq_right hs.ne']
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hr (h.trans (abs_axialDiff_le_dist hd x y)) (neg_nonpos.mpr hs.le))
    hs.le

/-- The partner term uses the retained joint axial positions, not equality of
the full rounded position law. The pairing is fixed before this conditional
fill (one may integrate this bound on the latent pair labels). -/
theorem filled_partner_integral_le (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (P Q : Measure (Config d N)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (I : Finset (Fin d)) (u : ℝ) (A : Finset (Fin N × Fin N))
    (hac : Q.map (fun Z i => roundX I u (Z i)) ≪ P.map (fun Z i => roundX I u (Z i)))
    (hsep : ∀ᵐ Z ∂Q, ∀ p ∈ A, r ≤ |lastCoord (Z p.1).1 - lastCoord (Z p.2).1|) :
    ∫ Z, (∑ p ∈ A, rieszPotential s ((Z p.1).1 - (Z p.2).1))
      ∂(fillLaw P (fun Z i => roundX I u (Z i)) Q) ≤ (A.card : ℝ) * (r^(-s)/s) := by
  let T : Config d N → Config d N := fun Z i => roundX I u (Z i)
  let R : Config d N → (Fin N → ℝ) := fun Z i => lastCoord (Z i).1
  have hT : Measurable T := Measurable.of_eval fun i =>
    (measurable_roundX I u).comp (measurable_pi_apply i)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_lastCoord.comp (measurable_pi_apply i).fst
  let G : Set (Fin N → ℝ) := {y | ∀ p ∈ A, r ≤ |y p.1 - y p.2|}
  have hG : MeasurableSet G := by
    simp only [G,ofPred_forall]
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ : p ∈ A => ?_
    have h1 : Measurable (fun y : Fin N → ℝ => y p.1) := measurable_pi_apply p.1
    have h2 : Measurable (fun y : Fin N → ℝ => y p.2) := measurable_pi_apply p.2
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (h1.sub h2))
  have hm : (fillLaw P T Q).map R = Q.map R :=
    map_axial_eq_fill (measurable_roundX I u) (lastCoord_roundX I u) hac
  have hA : ∀ᵐ y ∂(Q.map R), y ∈ G := (ae_map_iff hR.aemeasurable hG).mpr hsep
  have hB : ∀ᵐ Z ∂(fillLaw P T Q), R Z ∈ G := by
    apply ae_of_ae_map hR.aemeasurable
    rw [hm]
    exact hA
  have hprob : IsProbabilityMeasure (fillLaw P T Q) := isProbabilityMeasure_fillLaw hT hac
  let H : Config d N → ℝ := fun Z => ∑ p ∈ A, rieszPotential s ((Z p.1).1 - (Z p.2).1)
  let M := (A.card : ℝ) * (r ^ (-s) / s)
  have hMm : 0 ≤ M := by positivity
  have hHm : Measurable H :=
    Finset.measurable_sum _ fun p _ => (Impl.LaneF.restore_measurable_rieszPotential s).comp
      ((measurable_pi_apply p.1).fst.sub (measurable_pi_apply p.2).fst)
  have hH0 (Z : Config d N) : 0 ≤ H Z := Finset.sum_nonneg fun p _ => by
    rw [rieszPotential,ite_eq_right hs.ne']
    positivity
  have hHM : ∀ᵐ Z ∂(fillLaw P T Q), H Z ≤ M := by
    filter_upwards [hB] with Z hZ
    change ∀ p ∈ A, r ≤ |lastCoord (Z p.1).1 - lastCoord (Z p.2).1| at hZ
    unfold H M
    calc
      _ ≤ ∑ _p ∈ A, r^(-s)/s :=
        Finset.sum_le_sum fun p hp => partner_potential_le_axial hd hs hr (hZ p hp)
      _ = _ := by simp
  have hI : Integrable H (fillLaw P T Q) :=
    Integrable.of_bound hHm.aestronglyMeasurable M (hHM.mono fun Z hZ => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hH0 Z)] using hZ)
  have hi := integral_mono_ae hI (integrable_const M) hHM
  rwa [integral_const,probReal_univ,one_smul] at hi

/-- The precise power of N in the partner contribution. -/
theorem partner_rate_tendsto {a s c : ℝ} (hc : 0 < c) (_hs : 0 < s) (has : a*s < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((c * (n : ℝ)^(-a))^(-s) / s)) atTop (𝓝 0) := by
  have hp : 0 < 1-a*s := by linarith
  have ht := ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul (c^(-s)/s)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Function.comp_apply,Real.mul_rpow hc.le (Real.rpow_nonneg hn'.le _),
    ← Real.rpow_mul hn'.le, ← Real.rpow_neg_one, show -a * -s = a*s by ring]
  have he := Real.rpow_add hn' (a*s) (-1)
  rw [show -(1-a*s) = a*s + -1 by ring,he]
  ring

end KineticRiesz.Impl.LaneH.GibbsUltra
