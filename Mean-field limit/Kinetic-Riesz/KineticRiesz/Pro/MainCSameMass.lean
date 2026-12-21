module

public import KineticRiesz.Pro.MainCSameHit
public import KineticRiesz.Pro.MainCSameVelocity

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux

structure HitMass (d : ℕ) (F : Phase d → ℝ≥0∞) (C : ℝ≥0∞) (r τ p : ℝ) : Prop where
  meas : Measurable F
  fiber : ∀ x, ∫⁻ v : Pos d, F (x,v) ≤ C
  mass : ∫⁻ v, F v ≤ C * ENNReal.ofReal (r^d)
  single : p = 0 → ∀ x, ∫⁻ v : Pos d, F (x,v) ≤ C * ENNReal.ofReal ((r/τ)^d)

theorem hit_mass (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hpd : p < d) (M A : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h u r : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ v ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f v)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (htu : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    {wt : Phase d → ℝ} {m : Pos d → ℝ} {Pd : ℝ}
    (hw : Measurable wt) (hm : Measurable m) (hi : Integrable m)
    (hmM : ∀ v, 0 ≤ m v ∧ m v ≤ M) (hmI : ∫ v, m v ≤ A) (hPd : 0 ≤ Pd)
    (henv : ∀ x v v' : Pos d, ‖v'-v‖ ≤ Pd → wt (x,v') ≤ m v)
    (hdrift : ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd)
    (hu : u ∈ Icc u₀ t) (hu' : u < t) (hr : 0 < r) (z : Phase d),
      HitMass d (hitWt P z u r p wt) C r (t-u) p := by
  obtain ⟨J,hJ,hinv⟩ := inverse_velocity hd hp hpd (ENNReal.ofReal M) (ENNReal.ofReal A)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨L,hL,hvol⟩ := small_velocity_mass d
  obtain ⟨B,hB⟩ := occint_first d hd
  let I := ∫⁻ W in ball (0: Pos d) 1, ENNReal.ofReal (‖W‖^(-p))
  have hI : I ≠ ⊤ := (lintegral_ball_rpow_lt_top hd hpd).ne
  let V := volume (ball (0: Pos d) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  let D := ((B*4:ℝ≥0) : ℝ≥0∞)^(d+d) * ENNReal.ofReal (3^d) * V *
    (ENNReal.ofReal M * I + ENNReal.ofReal A)
  have hD : D ≠ ⊤ := by unfold D; finiteness
  refine ⟨J+D+L*ENNReal.ofReal M,by finiteness,?_⟩
  intro K χ f N R u₀ t h u r LF LR P hP hF hKR hN htu hsmall wt m Pd
    hw hm hi hmM hmI hPd henv hdrift hu hu' hr z
  have hP' := (pairPath_lip (fun w hw => hF w (Ioc_subset_Icc_self hw))
    hKR hN hP hu).continuous.measurable
  have hW (x v : Pos d) : ENNReal.ofReal (wt (x,v)) ≤ ENNReal.ofReal (m v) :=
    ENNReal.ofReal_le_ofReal (henv x v v (by simpa using hPd))
  have hm' (v) := ENNReal.ofReal_le_ofReal (hmM v).2
  have hμ : (∫⁻ v, ENNReal.ofReal (m v)) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => (hmM v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  have hm'' (x : Pos d) : Measurable (fun v => P ((x,v),z) u) :=
    hP'.comp (show Measurable (fun v : Pos d => ((x,v),z)) by fun_prop)
  refine ⟨hitWt_meas hw hP' z,?_,?_,?_⟩
  · intro x
    have hV' : Measurable (fun v => relV P z u (x,v)) :=
      (hm'' x).fst.snd.sub (hm'' x).snd.snd
    have hbound := hinv _ _ (endpoint_bound hP hF hKR hN htu hsmall hu hu' z x).2 hV' hm' hμ
    refine le_trans (lintegral_mono fun v => ?_) (hbound.trans (le_add_right (le_add_right le_rfl)))
    unfold hitWt
    exact mul_le_mul' (mul_le_of_le_one_left' (by simp [indicator]; split <;> simp)) (hW x v)
  · have hτ : 0 < h := lt_of_lt_of_le (sub_pos.mpr hu') ((sub_le_sub_left hu.1 t).trans htu)
    have hbound := hB hP hF hKR hN hτ (hu.1.trans hu.2) htu hsmall hu z hp hm hi hmM hmI
      henv hdrift (3*r/2)
    rw [show 2*(3*r/2) = 3*r by ring,Measure.addHaar_closedBall _ _ (by positivity),
      finrank_euclideanSpace_fin,mul_pow,ENNReal.ofReal_mul (by positivity)] at hbound
    refine hbound.trans (le_trans ?_ (mul_le_mul' (le_add_right (le_add_left le_rfl)) le_rfl))
    unfold D I V
    exact le_of_eq (by ac_rfl)
  · intro hp0 x
    have hX' : Measurable (fun v => relX P z u (x,v)) :=
      (hm'' x).fst.fst.sub (hm'' x).snd.fst
    have hbound := hvol _ _ _ (sub_pos.mpr hu') hr
      (endpoint_bound hP hF hKR hN htu hsmall hu hu' z x).1 hX'
    have hM := mul_le_mul' hbound (le_rfl : ENNReal.ofReal M ≤ ENNReal.ofReal M)
    have hi' : Measurable (fun v => (closedBall (0:Pos d) (3*r)).indicator (1:Pos d → ℝ≥0∞)
      (relX P z u (x,v))) := (measurable_one.indicator measurableSet_closedBall).comp hX'
    rw [← lintegral_mul_const _ hi',
      mul_right_comm L] at hM
    refine le_trans (lintegral_mono fun v => ?_)
      (hM.trans (mul_le_mul' (le_add_left le_rfl) le_rfl))
    rw [hitWt,hp0,neg_zero,ENNReal.rpow_zero,mul_one]
    exact mul_le_mul' le_rfl ((hW x v).trans (hm' v))

#print axioms hit_mass

end KineticRiesz.Pro.MainC
