module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# prop:criterion, #gronwall: lower Gronwall bound for a Lipschitz function (eq:pathratio)

If `u` is Lipschitz on `[a,b]` with `u a > 0`, and a.e. on `(a,b)`, wherever `u > 0`, we have
`u' ≥ -g u` with `g ≥ 0` integrable, then `u t ≥ u a · exp (-∫_a^t g)` on `[a,b]`. In particular
`u` never reaches zero. Consumer: #stopping, with `u(t) = Q_{N,m}(t, Z(t))` and `g = A m + E_{N,m}`, which gives
the two bounds of eq:pathratio.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

theorem lipschitzOnWith_log_Ici {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (Real.toNNReal c⁻¹) Real.log (Ici c) := by
  refine (convex_Ici c).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun x => x⁻¹)
    (fun x hx => (Real.hasDerivAt_log (hc.trans_le hx).ne').hasDerivWithinAt) fun x hx => ?_
  have hx0 : 0 < x := hc.trans_le hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hx0)]
  exact inv_anti₀ hc hx

/-- Core case: `u > 0` on all of `[a,t]`. -/
theorem le_of_logDeriv_ge_of_pos {u g : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) {L : ℝ≥0}
    (hu : LipschitzOnWith L u (Icc a t)) (hg : IntervalIntegrable g volume a t)
    (hd : ∀ᵐ s, s ∈ Ioo a t → ∃ u', HasDerivAt u u' s ∧ -(g s * u s) ≤ u')
    (hpos : ∀ s ∈ Icc a t, 0 < u s) : u a * Real.exp (-∫ s in a..t, g s) ≤ u t := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hat) hu.continuousOn
  have hc : 0 < u s₀ := hpos s₀ hs₀
  have huAC : AbsolutelyContinuousOnInterval u a t := by
    rw [← uIcc_of_le hat] at hu; exact hu.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval (Real.log ∘ u) a t :=
    (lipschitzOnWith_log_Ici hc).comp_absolutelyContinuousOnInterval
      (fun s hs => hmin (by rwa [uIcc_of_le hat] at hs)) huAC
  have hFTC := hv.integral_deriv_eq_sub
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ a := by simp [ae_iff, measure_singleton]
  have h2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff, measure_singleton]
  have hae : (fun s => -g s) ≤ᵐ[volume.restrict (Icc a t)] deriv (Real.log ∘ u) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd, h1, h2] with s hds hsa hst hs
    obtain ⟨u', hu'd, hge⟩ := hds ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hst⟩
    have hus := hpos s hs
    have hl : HasDerivAt (fun x => Real.log (u x)) (u' / u s) s := hu'd.log hus.ne'
    have hcomp : (Real.log ∘ u) = fun x => Real.log (u x) := rfl
    rw [hcomp, hl.deriv, le_div_iff₀ hus]
    linarith
  have hmono := intervalIntegral.integral_mono_ae_restrict hat hg.neg hv.intervalIntegrable_deriv hae
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hmono
  rw [hFTC] at hmono
  have ha := hpos a ⟨le_rfl, hat⟩
  have ht := hpos t ⟨hat, le_rfl⟩
  have hle : Real.log (u a) + -∫ s in a..t, g s ≤ Real.log (u t) := by
    simp only [Function.comp_apply] at hmono; linarith
  have h := Real.exp_le_exp.2 hle
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log ht] at h

/-- #gronwall: lower Gronwall bound; in particular `u` stays positive on `[a,b]`. -/
theorem gronwall_below {u g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hu : LipschitzOnWith L u (Icc a b)) (hg : IntervalIntegrable g volume a b) (hg0 : ∀ s, 0 ≤ g s)
    (hd : ∀ᵐ s, s ∈ Ioo a b → 0 < u s → ∃ u', HasDerivAt u u' s ∧ -(g s * u s) ≤ u')
    (ha : 0 < u a) : ∀ t ∈ Icc a b, u a * Real.exp (-∫ s in a..t, g s) ≤ u t := by
  have hsub : ∀ {t}, t ∈ Icc a b → Icc a t ⊆ Icc a b := fun ht => Icc_subset_Icc_right ht.2
  have hgsub : ∀ {t}, t ∈ Icc a b → IntervalIntegrable g volume a t := fun ht =>
    hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub ht)
  have hcore : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, 0 < u s) →
      u a * Real.exp (-∫ s in a..t, g s) ≤ u t := fun t ht hpos =>
    le_of_logDeriv_ge_of_pos ht.1 (hu.mono (hsub ht)) (hgsub ht)
      (by filter_upwards [hd] with s hs hs'
          exact hs ⟨hs'.1, hs'.2.trans_le ht.2⟩ (hpos s ⟨hs'.1.le, hs'.2.le⟩)) hpos
  have hallpos : ∀ s ∈ Icc a b, 0 < u s := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t₀, ht₀, hut₀⟩ := hcon
    set S := {s ∈ Icc a b | u s ≤ 0} with hS
    have hScl : IsClosed S := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSne : S.Nonempty := ⟨t₀, ht₀, hut₀⟩
    have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    have hsm := hScl.csInf_mem hSne hSbdd
    set s := sInf S
    have has : a < s := by
      rcases eq_or_lt_of_le hsm.1.1 with h | h
      · exfalso; have := hsm.2; rw [← h] at this; linarith
      · exact h
    have hbelow : ∀ r ∈ Ico a s, 0 < u r := fun r hr => by
      have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.le.trans hsm.1.2⟩
      by_contra hneg
      push_neg at hneg
      exact absurd (csInf_le hSbdd ⟨hr', hneg⟩) (not_le.2 hr.2)
    set c := u a * Real.exp (-∫ x in a..b, g x)
    have hcpos : 0 < c := mul_pos ha (Real.exp_pos _)
    have hge : ∀ r ∈ Ico a s, c ≤ u r := fun r hr => by
      have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.le.trans hsm.1.2⟩
      have h1 := hcore r hr' fun x hx => hbelow x ⟨hx.1, hx.2.trans_lt hr.2⟩
      have hint : ∫ x in a..r, g x ≤ ∫ x in a..b, g x :=
        intervalIntegral.integral_mono_interval le_rfl hr.1 hr'.2
          (Eventually.of_forall fun x => hg0 x) hg
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hint)) ha.le) h1
    have hne : (𝓝[Ico a s] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico has.ne]; exact ⟨has.le, le_rfl⟩)
    have hcont : Tendsto u (𝓝[Ico a s] s) (𝓝 (u s)) :=
      ((hu.continuousOn s hsm.1).mono fun r hr => ⟨hr.1, hr.2.le.trans hsm.1.2⟩).tendsto
    have hus : c ≤ u s := ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hge)
    linarith [hsm.2]
  exact fun t ht => hcore t ht fun s hs => hallpos s (hsub ht hs)

end KineticRiesz.Impl.LaneE.Criterion
