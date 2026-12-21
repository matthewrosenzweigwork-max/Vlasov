module
public import KineticRiesz.LaneG.FailureLaw

public section
noncomputable section
namespace KRCycles
open MeasureTheory Function Set
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α]

/-- Entry and marginal estimates for an oriented observed pair, prior to relabelling. -/
structure Bounds (J : Measure (α × α)) (P : Measure α) (m M : ℝ≥0∞) : Prop where
  mass : J univ ≤ 1
  density : J ≤ M • P.prod P
  marg : J.map Prod.fst + J.map Prod.snd ≤ (2 * m) • P

@[expose] def orient (J : Measure (α × α)) : Measure (α × α) :=
  (2 : ℝ≥0∞)⁻¹ • (J + J.map Prod.swap)

theorem orient_mass {J : Measure (α × α)} (h : J univ ≤ 1) : orient J univ ≤ 1 := by
  rw [orient, Measure.smul_apply, Measure.add_apply, Measure.map_apply measurable_swap
    MeasurableSet.univ, preimage_univ, smul_eq_mul, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact h

theorem orient_density {J : Measure (α × α)} {P : Measure α} [IsProbabilityMeasure P]
    {m M : ℝ≥0∞} (h : Bounds J P m M) :
    ∃ k : α → α → ℝ≥0∞, Measurable (uncurry k) ∧ (∀ x y, k x y = k y x) ∧
      (∀ x y, k x y ≤ M) ∧ orient J = (P.prod P).withDensity (uncurry k) := by
  have : IsFiniteMeasure J := ⟨h.mass.trans_lt ENNReal.one_lt_top⟩
  let r := J.rnDeriv (P.prod P)
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have ha : r ≤ᵐ[P.prod P] fun _ => M := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite mr fun A hA _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (h.density A)
  let g (z) := min (r z) M
  have mg : Measurable g := mr.min measurable_const
  have e : (P.prod P).withDensity g = J := by
    refine (withDensity_congr_ae ?_).trans
      (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le_smul h.density))
    filter_upwards [ha] with x hx using min_eq_left hx
  have es : (P.prod P).withDensity (g ∘ Prod.swap) = J.map Prod.swap := by
    ext S hS
    rw [Measure.map_apply measurable_swap hS, ← e, withDensity_apply _ hS,
        withDensity_apply _ (measurable_swap hS), ← lintegral_indicator hS,
        ← lintegral_indicator (measurable_swap hS)]
    conv_lhs => rw [← Measure.prod_swap (μ := P) (ν := P)]
    rw [lintegral_map ((mg.comp measurable_swap).indicator hS) measurable_swap]
    exact lintegral_congr fun x => by
      by_cases hx : x.swap ∈ S <;> simp [hx]
  let k (x y : α) := (2 : ℝ≥0∞)⁻¹ * (g (x,y) + g (y,x))
  refine ⟨k, measurable_const.mul (mg.add (mg.comp measurable_swap)), ?_, ?_, ?_⟩
  · intro x y
    unfold k
    rw [add_comm]
  · intro x y
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (M + M) := mul_le_mul' le_rfl (add_le_add (min_le_right _ _) (min_le_right _ _))
      _ = M := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · change _ = (P.prod P).withDensity ((2 : ℝ≥0∞)⁻¹ • (g + g ∘ Prod.swap))
    rw [withDensity_smul _ (mg.add (mg.comp measurable_swap)), withDensity_add_left mg, es, e]
    rfl

theorem orient_marg {J : Measure (α × α)} {P : Measure α} {m M : ℝ≥0∞}
    (h : Bounds J P m M) : (orient J).map Prod.fst ≤ m • P := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply measurable_fst hA, orient, Measure.smul_apply, Measure.add_apply,
      Measure.map_apply measurable_swap (measurable_fst hA), smul_eq_mul]
  have t := h.marg A
  rw [Measure.add_apply, Measure.map_apply measurable_fst hA, Measure.map_apply measurable_snd hA] at t
  refine (mul_le_mul' le_rfl t).trans ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem Bounds.kernel {J : Measure (α × α)} {P : Measure α} [IsProbabilityMeasure P]
    {m M : ℝ≥0∞} (h : Bounds J P m M) :
    ∃ k : α → α → ℝ≥0∞, Measurable (uncurry k) ∧ (∀ x y, k x y = k y x) ∧
      (∀ x, ∫⁻ y, k x y ∂P ≤ m) ∧ (∫⁻ x, ∫⁻ y, k x y ^ 2 ∂P ∂P ≤ M) ∧
      orient J = (P.prod P).withDensity (uncurry k) := by
  obtain ⟨k,hk,hs,hm,he⟩ := orient_density h
  let f x := ∫⁻ y, k x y ∂P
  have mf : Measurable f := hk.lintegral_prod_right'
  have hf : ∀ᵐ x ∂P, f x ≤ m := by
    change f ≤ᵐ[P] fun _ => m
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite mf fun A hA _ => ?_
    rw [setLIntegral_const]
    have e := orient_marg h A
    rw [Measure.map_apply measurable_fst hA, he, withDensity_apply _ (measurable_fst hA),
        show (Prod.fst ⁻¹' A : Set (α × α)) = A ×ˢ univ by ext; simp,
        setLIntegral_prod _ hk.aemeasurable, Measure.restrict_univ] at e
    exact e
  let S := {z : α × α | f z.1 ≤ m ∧ f z.2 ≤ m}
  have hS : MeasurableSet S := (measurableSet_le (mf.comp measurable_fst) measurable_const).inter
    (measurableSet_le (mf.comp measurable_snd) measurable_const)
  let u := S.indicator (uncurry k)
  have hu : Measurable u := hk.indicator hS
  have uh : ∀ z, u z ≤ uncurry k z := by
    intro z
    by_cases hz : z ∈ S <;> simp [u,hz]
  refine ⟨curry u, hu, ?_, ?_, ?_, he.trans (withDensity_congr_ae ?_)⟩
  · intro x y
    by_cases hx : f x ≤ m <;> by_cases hy : f y ≤ m <;>
      simp [u, S, hx, hy, curry, hs x y]
  · intro x
    by_cases hx : f x ≤ m
    · exact (lintegral_mono fun y => uh (x,y)).trans hx
    · simp [curry, u, S, hx]
  · have ht := orient_mass h.mass
    rw [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
    simp only [curry]
    rw [← lintegral_prod (fun z => u z ^ 2) (hu.pow_const 2).aemeasurable]
    calc
      _ ≤ ∫⁻ z, M * uncurry k z ∂P.prod P := lintegral_mono fun z => by
        rw [pow_two]
        exact mul_le_mul' ((uh z).trans (hm _ _)) (uh z)
      _ ≤ M := by rw [lintegral_const_mul M hk]; simpa using mul_le_mul' (le_refl M) ht
  · have hf' : ∀ᵐ z ∂P.prod P, f z.1 ≤ m := by
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_le mf measurable_const)).mp
      simpa [Measure.map_fst_prod] using hf
    have hf'' : ∀ᵐ z ∂P.prod P, f z.2 ≤ m := by
      apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_le mf measurable_const)).mp
      simpa [Measure.map_snd_prod] using hf
    filter_upwards [hf',hf''] with z hz hz'
    exact (indicator_of_mem (show z ∈ S from ⟨hz,hz'⟩) _).symm

end KRCycles
end
