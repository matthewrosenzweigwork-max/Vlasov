module

public import KineticRiesz.Pro.Propagator
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Exchange of the time and position integrals in the packet proof
The initial-position coefficient is compactly supported. The support,
including its boundary, controls all three integrals. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {τ lam : ℝ} {a : ℝ → ℝ} {b : Pos d → V →L[ℝ] ℝ} {F : ℝ → Pos d → V}

def avg (a : ℝ → ℝ) (b : Pos d → V →L[ℝ] ℝ) (F : ℝ → Pos d → V) (u : ℝ) :=
  a u * ∫ ξ, b ξ (F u ξ)

def cart (a : ℝ → ℝ) (b : Pos d → V →L[ℝ] ℝ) (F : ℝ → Pos d → V) (q : ℝ × Pos d) :=
  a q.1 * b q.2 (F q.1 q.2)

omit [CompleteSpace V] in
theorem cart_int (ha : ContinuousOn a (Icc 0 τ))
    (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ)) :
    Integrable (cart a b F) ((volume.restrict (Ioc 0 τ)).prod volume) := by
  have hc : ContinuousOn (cart a b F) (Icc 0 τ ×ˢ univ) :=
    (ha.comp continuousOn_fst (fun _ hq => hq.1)).mul
      ((hb.comp continuous_snd).continuousOn.clm_apply hf)
  have hi : IntegrableOn (cart a b F) (Icc 0 τ ×ˢ tsupport b) (volume.prod volume) :=
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod hb')
  have hs : IntegrableOn (cart a b F) (univ ×ˢ tsupport b)
      ((volume.restrict (Ioc 0 τ)).prod volume) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
    exact hi.mono_set (prod_mono Ioc_subset_Icc_self (Subset.refl _))
  apply hs.integrable_of_forall_notMem_eq_zero
  intro q hq
  have hq' : q.2 ∉ tsupport b := fun hz => hq ⟨mem_univ _, hz⟩
  simp only [cart, image_eq_zero_of_notMem_tsupport hq', zero_apply, mul_zero]

omit [CompleteSpace V] in
theorem avg_int (hτ : 0 ≤ τ) (ha : ContinuousOn a (Icc 0 τ))
    (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ)) :
    IntervalIntegrable (avg a b F) volume 0 τ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
  unfold IntegrableOn avg
  simpa only [cart, integral_const_mul] using (cart_int ha hb hb' hf).integral_prod_left

omit [CompleteSpace V] in
theorem spatial_int (u : ℝ) (hu : u ∈ Icc 0 τ) (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ)) :
    Integrable (fun ξ => b ξ (F u ξ)) := by
  have hc : Continuous (F u) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) (fun ξ => ⟨hu,mem_univ _⟩)
  apply ((hb.clm_apply hc).continuousOn.integrableOn_compact hb').integrable_of_forall_notMem_eq_zero
  intro ξ hξ
  rw [image_eq_zero_of_notMem_tsupport hξ, zero_apply]

theorem exchange (hτ : 0 ≤ τ) (ha : ContinuousOn a (Icc 0 τ))
    (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ)) :
    (∫ ξ, b ξ (lam • ∫ u in (0 : ℝ)..τ, a u • F u ξ)) =
      lam * ∫ u in (0 : ℝ)..τ, avg a b F u := by
  have e (ξ : Pos d) :
      b ξ (lam • ∫ u in (0 : ℝ)..τ, a u • F u ξ) =
        lam * ∫ u in (0 : ℝ)..τ, cart a b F (u,ξ) := by
    have hc : ContinuousOn (fun u => a u • F u ξ) (Icc 0 τ) :=
      ha.smul (hf.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu,mem_univ _⟩))
    rw [map_smul, ← (b ξ).intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc hτ)]
    simp only [map_smul, smul_eq_mul, cart]
  simp only [e, integral_const_mul]
  simp only [intervalIntegral.integral_of_le hτ]
  have hsw := integral_integral_swap (f := fun u ξ => cart a b F (u,ξ)) (cart_int ha hb hb' hf)
  rw [← hsw]
  simp only [cart, avg, integral_const_mul]

omit [CompleteSpace V] in
theorem avg_add {G : ℝ → Pos d → V} (u : ℝ) (hu : u ∈ Icc 0 τ)
    (a : ℝ → ℝ) (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry G) (Icc 0 τ ×ˢ univ)) :
    avg a b (fun v ξ => F v ξ + G v ξ) u = avg a b F u + avg a b G u := by
  simp only [avg, map_add, integral_add (spatial_int u hu hb hb' hf) (spatial_int u hu hb hb' hg), mul_add]

theorem exchange_three {R G : ℝ → Pos d → V} (hτ : 0 ≤ τ) (ha : ContinuousOn a (Icc 0 τ))
    (hb : Continuous b) (hb' : HasCompactSupport b)
    (hr : ContinuousOn (Function.uncurry R) (Icc 0 τ ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry G) (Icc 0 τ ×ˢ univ)) :
    (∫ ξ, b ξ (lam • ∫ u in (0 : ℝ)..τ, a u • (R u ξ + (F u ξ + G u ξ)))) =
      lam * ((∫ u in (0 : ℝ)..τ, avg a b R u) +
        ((∫ u in (0 : ℝ)..τ, avg a b F u) + ∫ u in (0 : ℝ)..τ, avg a b G u)) := by
  have hfg : ContinuousOn (Function.uncurry (fun u ξ => F u ξ + G u ξ)) (Icc 0 τ ×ˢ univ) := hf.add hg
  have hc : ContinuousOn (Function.uncurry (fun u ξ => R u ξ + (F u ξ + G u ξ))) (Icc 0 τ ×ˢ univ) :=
    hr.add hfg
  have hi := avg_int hτ ha hb hb' hr
  have hj := avg_int hτ ha hb hb' hf
  have hk := avg_int hτ ha hb hb' hg
  refine (exchange hτ ha hb hb' hc).trans ?_
  rw [← intervalIntegral.integral_add hj hk, ← intervalIntegral.integral_add hi (hj.add hk)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hτ]
  intro u hu
  exact (avg_add u hu a hb hb' hr hfg).trans (congrArg (_ + ·) (avg_add u hu a hb hb' hf hg))

#print axioms exchange_three
end KineticRiesz.Pro.Propagator
end
