module
public import KineticRiesz.Ext.KRTag.Response
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d m : ℕ} {T : ℝ≥0} {L : ℝ}
local notation "I" => Icc (0:ℝ) T
local notation "μ" => (volume.restrict I : Measure ℝ)
local notation "V" => VelSpace d T m
local notation "P" => TagSpace d T m

variable (tν : Fin m → ℝ) {A : ℝ → Pos d →L[ℝ] Pos d}
    (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L)


lemma raw_fst (U : C(I,Pos d)) (t : I) :
    pathPos (rawPath hm hb U) t = U t +
      ∫ u in (0:ℝ)..t, (pathVel (rawPath hm hb U) (clampT T u)) := by
  have hp := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm
    (raw_int hm hb U t t.2)
  have e := congrArg Prod.fst (raw_eq hm hb U t t.2)
  change (raw hm hb U t).1 = U (clampT T t) +
    (∫ s in (0:ℝ)..t, tagField A s (raw hm hb U s)).1 at e
  change (∫ s in (0:ℝ)..t, (raw hm hb U s).2) =
    (∫ s in (0:ℝ)..t, tagField A s (raw hm hb U s)).1 at hp
  rw [← hp,show clampT T t = t from projIcc_val T.2 t] at e
  refine e.trans (congrArg (U t + ·) (intervalIntegral.integral_congr ?_))
  intro r hr
  rw [uIcc_of_le t.2.1] at hr
  have hr' : r ∈ I := ⟨hr.1,hr.2.trans t.2.2⟩
  dsimp only
  rw [show clampT T r = ⟨r,hr'⟩ from projIcc_of_mem T.2 hr']
  rfl

lemma raw_snd (U : C(I,Pos d)) (t : I) :
    pathVel (rawPath hm hb U) t = 
      ∫ u in (0:ℝ)..t, A u (pathPos (rawPath hm hb U) (clampT T u)) := by
  have hp := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm
    (raw_int hm hb U t t.2)
  have e := congrArg Prod.snd (raw_eq hm hb U t t.2)
  change (raw hm hb U t).2 = 0 +
    (∫ s in (0:ℝ)..t, tagField A s (raw hm hb U s)).2 at e
  change (∫ s in (0:ℝ)..t, A s (raw hm hb U s).1) =
    (∫ s in (0:ℝ)..t, tagField A s (raw hm hb U s)).2 at hp
  rw [← hp,zero_add] at e
  refine e.trans (intervalIntegral.integral_congr ?_)
  intro r hr
  rw [uIcc_of_le t.2.1] at hr
  have hr' : r ∈ I := ⟨hr.1,hr.2.trans t.2.2⟩
  dsimp only
  rw [show clampT T r = ⟨r,hr'⟩ from projIcc_of_mem T.2 hr']
  rfl

theorem response_first (J : V) (t : I) :
    (response tν hm hb J).1 t =
      ∫ u in (0:ℝ)..t, ((response tν hm hb J).2.1 : ℝ → Pos d) u := by
  let v := pathVel (rawPath hm hb (impulsePrim J))
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hi : IntervalIntegrable (v ∘ clampT T) volume 0 t := (v.continuous.comp hc).intervalIntegrable (0:ℝ) (t:ℝ)
  rw [response_pos,response_vel,raw_fst]
  change (∫ u in (0:ℝ)..t, J.1 u) + (∫ u in (0:ℝ)..t, (v ∘ clampT T) u) =
    ∫ u in (0:ℝ)..t, ((J.1 + (velRecord tν v).1) : Lp (Pos d) 1 μ) u
  rw [← intervalIntegral.integral_add (impulse_integrable J t) hi]
  symm
  refine intervalIntegral.integral_congr_ae_restrict (Eventually.filter_mono (ae_mono (short_mono t)) ?_)
  filter_upwards [Lp.coeFn_add J.1 (velRecord tν v).1, velRecord_ae tν v] with s h₁ h₂
  rw [h₁,Pi.add_apply,h₂]
  rfl

theorem response_integrable (J : V) :
    IntervalIntegrable (fun u => A u ((response tν hm hb J).1 (clampT T u))) volume 0 T := by
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  let X := (response tν hm hb J).1
  refine intervalIntegrable_of_meas_le (φ := fun u => L * ‖X (clampT T u)‖)
    (measurable_clm_apply_gen hm (X.continuous.comp hc).measurable)
    (continuous_const.mul (X.continuous.comp hc).norm) ?_ 0 T
  intro u
  exact ((A u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _))

theorem response_second (htν : ∀ ν, tν ν ∈ I) (J K : V) :
    starDist tν (fun t => ∫ u in (0:ℝ)..t, A u ((response tν hm hb J).1 (clampT T u)))
      ((response tν hm hb J).2 - K) ≤ (m+1:ℝ≥0∞) * ‖K-J‖ₑ := by
  let v := pathVel (rawPath hm hb (impulsePrim J))
  let Y (t : ℝ) := ∫ u in (0:ℝ)..t, A u ((response tν hm hb J).1 (clampT T u))
  have hY (t : ℝ) (ht : t ∈ I) : v (clampT T t) = Y t := by
    unfold Y
    simp_rw [response_pos]
    rw [show clampT T t = ⟨t,ht⟩ from projIcc_of_mem T.2 ht]
    exact raw_snd hm hb (impulsePrim J) ⟨t,ht⟩
  have he : ((velRecord tν v).1 : ℝ → Pos d) =ᵐ[μ] Y := by
    filter_upwards [velRecord_ae tν v,ae_restrict_mem measurableSet_Icc] with s hs ht
    exact hs.trans (hY s ht)
  have ho : ∀ ν, Y (tν ν) = (velRecord tν v).2 ν :=
    fun ν => (hY _ (htν ν)).symm
  have ht := (starDist_bounds tν Y (velRecord tν v) ((response tν hm hb J).2 - K) he ho).2
  have heq : velRecord tν v - ((response tν hm hb J).2 - K) = K - J := by
    rw [response_vel]
    unfold v
    abel
  rw [heq] at ht
  exact ht

theorem response_second_exact (htν : ∀ ν, tν ν ∈ I) (J : V) :
    starDist tν (fun t => ∫ u in (0:ℝ)..t, A u ((response tν hm hb J).1 (clampT T u)))
      ((response tν hm hb J).2 - J) = 0 :=
  nonpos_iff_eq_zero.mp (by
    simpa only [sub_self,enorm_zero,mul_zero] using
      response_second tν hm hb htν J J)

#print axioms response_first
#print axioms response_integrable
#print axioms response_second_exact
end KineticRiesz.Pro.Tagged
