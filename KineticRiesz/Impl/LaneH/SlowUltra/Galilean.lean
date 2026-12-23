module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageJointLaw
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeMeanEnergyAt
public import Mathlib.MeasureTheory.Group.IntegralConvolution

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal
variable {d N : ℕ}

/-- Common phase translation of the original labeled configuration. -/
def shiftConfig (u : Phase d) (Z : Config d N) : Config d N := fun i => Z i + u

def shiftAlong (t : ℝ) (u : Phase d) : Phase d := (u.1 + t • u.2,u.2)

theorem noCollision_shiftConfig {Z : Config d N} (hZ : NoCollision Z) (u : Phase d) :
    NoCollision (shiftConfig u Z) := fun i j hij h => hZ i j hij (add_right_cancel h)

theorem odeField_shiftConfig (s κ : ℝ) (u : Phase d) (Z : Config d N) :
    odeField s κ (shiftConfig u Z) = shiftConfig (u.2,0) (odeField s κ Z) := by
  funext j
  unfold shiftConfig odeField pairField
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_add,Prod.fst_add,add_zero,add_sub_add_right_eq_sub]

theorem shiftAlong_hasDerivAt (t : ℝ) (u : Phase d) :
    HasDerivAt (fun r => shiftAlong r u) (u.2,0) t := by
  exact (((hasDerivAt_id t).smul_const u.2).const_add u.1).prodMk (hasDerivAt_const t u.2) |>.congr_deriv (by simp)

theorem shift_global_flow (u : Phase d) {s κ : ℝ} {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s κ (w t)) t) :
    ∀ t, NoCollision (shiftConfig (shiftAlong t u) (w t)) ∧
      HasDerivAt (fun r => shiftConfig (shiftAlong r u) (w r))
        (odeField s κ (shiftConfig (shiftAlong t u) (w t))) t := by
  intro t
  refine ⟨noCollision_shiftConfig (hw t).1 _,?_⟩
  rw [odeField_shiftConfig]
  apply hasDerivAt_pi.2
  intro i
  exact ((hasDerivAt_pi.1 (hw t).2 i).add (shiftAlong_hasDerivAt t u))

theorem endFlow_shiftConfig {s : ℝ} (hs : 0 ≤ s) (u : Phase d) {Z : Config d N}
    (hZ : NoCollision Z) (t : ℝ) :
    endFlow d N s t (shiftConfig u Z) =
      shiftConfig (shiftAlong t u) (endFlow d N s t Z) := by
  obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
  have h := endFlow_of_global hs (shift_global_flow u hw) t 0
  have h0' : shiftAlong 0 u = u := by rcases u with ⟨x,v⟩; simp [shiftAlong]
  rw [h0',h0,add_zero] at h
  have hw' := endFlow_of_global hs hw t 0
  rw [h0,add_zero] at hw'
  rw [h,hw']

/-- Energy remains on the shifted physical family; the interaction term is
unchanged and the kinetic increment is controlled by the original velocity. -/
theorem particleEnergy_shift_bound {s : ℝ} {Z : Config d N} (u : Phase d)
    {R : ℝ} (hR : 0 ≤ R) (hV : ∀ i : Fin N, ‖(Z i).2‖ ≤ R) :
    |particleEnergy s (shiftConfig u Z) - particleEnergy s Z| ≤
      R*‖u.2‖ + ‖u.2‖^2/2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (shiftConfig u Z) Z]
    simp only [sub_self,abs_zero]
    positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hp (i : Fin N) : |‖(Z i).2+u.2‖^2 - ‖(Z i).2‖^2| ≤ 2*R*‖u.2‖ + ‖u.2‖^2 := by
    have he : ‖(Z i).2+u.2‖^2 - ‖(Z i).2‖^2 = 2*inner ℝ (Z i).2 u.2 + ‖u.2‖^2 := by rw [norm_add_sq_real]; ring
    rw [he]
    have h := abs_real_inner_le_norm (Z i).2 u.2
    have h' : |inner ℝ (Z i).2 u.2| ≤ R*‖u.2‖ := h.trans (mul_le_mul_of_nonneg_right (hV i) (norm_nonneg _))
    calc
      _ ≤ |2*inner ℝ (Z i).2 u.2|+|‖u.2‖^2| := abs_add_le _ _
      _ = 2*|inner ℝ (Z i).2 u.2|+‖u.2‖^2 := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
          show |‖u.2‖^2| = ‖u.2‖^2 from abs_of_nonneg (sq_nonneg _)]
      _ ≤ _ := by linarith
  have hfin : |∑ i : Fin N, (‖(Z i).2+u.2‖^2 - ‖(Z i).2‖^2)| ≤ (N:ℝ)*(2*R*‖u.2‖ + ‖u.2‖^2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i))
  unfold particleEnergy
  simp only [shiftConfig,Prod.snd_add,Prod.fst_add,add_sub_add_right_eq_sub]
  rw [← mul_sub,← Finset.sum_sub_distrib,← div_eq_inv_mul]
  rw [abs_div,abs_of_pos (mul_pos two_pos hN'),div_le_iff₀ (mul_pos two_pos hN')]
  convert hfin using 1
  ring

def sharedShiftLaw (P : Measure (Config d N)) (R : Measure (Phase d)) : Measure (Config d N) :=
  (P.prod R).map (fun p => shiftConfig p.2 p.1)

theorem sharedShiftLaw_marg {k : ℕ} (hk : k ≤ N) (P : Measure (Config d N)) (R : Measure (Phase d))
    [SFinite R] :
    margLE k hk (sharedShiftLaw P R) = sharedShiftLaw (margLE k hk P) R := by
  let π := fun (Z : Config d N) i => Z (Fin.castLE hk i)
  have hπ : Measurable π := measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  have hS (m : ℕ) : Measurable (fun p : Config d m × Phase d => shiftConfig p.2 p.1) :=
    measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  unfold sharedShiftLaw margLE
  rw [Measure.map_map hπ (hS N)]
  conv_rhs =>
    rw [← Measure.map_id (μ := R),Measure.map_prod_map P R hπ measurable_id,
      Measure.map_map (hS k) (hπ.prodMap measurable_id)]
  rfl

end KineticRiesz.Impl.LaneH.SlowUltra
