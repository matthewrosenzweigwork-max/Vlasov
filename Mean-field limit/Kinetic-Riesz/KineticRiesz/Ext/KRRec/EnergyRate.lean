module
public import KineticRiesz.Ext.KRRec.CentralEnergy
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


lemma energy_rate (H : Powers d s a b c η) (hlam : 0 < lam) (hr : 0 < r) (hR : 0 < R)
    (V L : ℝ) :
    Tendsto (fun n : ℕ => L * stepH a (2*n) *
      (Real.sqrt (2 * ((2*n:ℕ):ℝ) * energyScale d s lam c r V R (2*n)) / ((2*n:ℕ):ℝ)))
      atTop (𝓝 0) := by
  have hex : (c*d-1)/2 < a := by
    have ht := mul_pos H.cp (show 0 < 2 - η by linarith [H.heta1])
    linarith [H.hforce]
  have hs := H.hs
  have hd := sub_pos.mpr H.hsd
  have hA : 0 ≤ motionBase s lam r V := by unfold motionBase; positivity
  have hB : 0 ≤ motionTail d s lam R := by unfold motionTail packK; positivity
  have hN : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp double_inf
  have ht := (((tendsto_rate H.ha hex hA hB).comp hN).const_mul L)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  let N := ((2*n:ℕ):ℝ)
  have e : 2*N*energyScale d s lam c r V R (2*n) = N^2 *
      (motionBase s lam r V + motionTail d s lam R * N^(c*d-1)) := by
    unfold N energyScale
    ring
  rw [e,Real.sqrt_mul (sq_nonneg N),Real.sqrt_sq hn.le,mul_div_cancel_left₀ _ hn.ne',mul_assoc]
  rfl
variable {u W₀ : ℝ} {E : ℕ → ℕ → ℝ}
    {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}

lemma Setup.central_data (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      IsProbabilityMeasure (roundCentralLaw (params D j)
        (fun w => w ∈ event D j a b c u (E j) V W₀ n) (Y j n)) ∧
      ∀ᵐ Z ∂roundCentralLaw (params D j) (fun w => w ∈ event D j a b c u (E j) V W₀ n) (Y j n),
        NoCollision Z ∧ groupEnergy s (lam / (2*n:ℕ)) Z ≤
          energyScale d s lam c r (r/2 + (D.ρP + U)) R (2*n) := by
  filter_upwards [T.insert,T.hm,T.hx] with j hp hm hx
  filter_upwards [hp,hm,hx,T.ht,eventually_gt_atTop 0] with n hi hm' hx' ht hn
  have hA := event_meas (a:=a) (b:=b) (c:=c) (u:=u) (E:=E j) (V:=V) (R:=W₀) T.H.hd T.hD j n
  have hπ := params_prob T.H.hd T.hD j
  have hprob := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (mass_ge T.H.hd T.hD hi)).ne'
  refine ⟨isProbabilityMeasure_roundCentralLaw _ _ _ hprob,?_⟩
  rw [roundCentralLaw]
  apply (ae_map_iff hm'.aemeasurable ((isOpen_noCollision d _).measurableSet.inter
    (measurableSet_le (measurable_groupEnergy T.H.hs _) measurable_const))).mpr
  rw [ProbabilityTheory.cond]
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' hA).2
  filter_upwards [hx'] with w hw hw' using
    energyScale_bound T.H T.hD ht (by omega) (hw hw')

end KineticRiesz.Pro.Round.Recovery
