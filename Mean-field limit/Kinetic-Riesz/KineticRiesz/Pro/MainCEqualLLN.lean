module
public import KineticRiesz.Pro.ClassSameVar
public import KineticRiesz.Pro.MainCUstatL1

/-! This is a compatibility copy of the candidate's same-label estimates. The
unmodified MainCSameMean and MainCPairM each declare a different MainC.pairMean.
The former and its users are isolated here in MainC.Equal so the derivative
expansion and the same-label law of large numbers can be used together.
See MainCSameMean, MainCSameL1, MainCSameL2, MainCSameApprox, MainCSameUI.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- MainCSameMean.lean
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Pro.Class
variable {d N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
  {b a : Phase d → Phase d → ℝ}

def pairMean (b : Phase d → Phase d → ℝ) :=
  ∫ z, Function.uncurry b z ∂μ.prod μ

def sameDev (b : Phase d → Phase d → ℝ) (Z : Config d N) : ℝ :=
  ((N:ℝ)-1)⁻¹ * ustat b Z - (N:ℝ)/((N:ℝ)-1)*pairMean μ b

def pairAdj (b : Phase d → Phase d → ℝ) (_i _j : Fin N) (x y : Phase d) :=
  b x y - pairMean μ b

def sameProd (μ : Measure (Phase d)) (N : ℕ) := Measure.pi (fun _ : Fin N => μ)

instance (N : ℕ) : IsProbabilityMeasure (sameProd μ N) := by unfold sameProd; infer_instance

lemma offPairsN : (offPairs N).card = N*(N-1) := by
  have he : offPairs N = Finset.offDiag Finset.univ := by
    ext p; simp [mem_offPairs,Finset.mem_offDiag]
  rw [he, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

omit [IsProbabilityMeasure μ] in
lemma sameDev_sum (hN : 2 ≤ N) (b : Phase d → Phase d → ℝ) (Z : Config d N) :
    sameDev μ b Z =
    (((N:ℝ)-1)^2)⁻¹ * ∑ p ∈ offPairs N, pairEval (pairAdj μ b) p Z := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn' := sub_pos.mpr hn
  have he : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) = offPairs N := by
    ext p; simp [mem_offPairs]
  simp only [sameDev,ustat,he,pairEval,pairAdj,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,offPairsN,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  field_simp

lemma pairAdj_int (hb : Integrable (Function.uncurry b) (μ.prod μ))
    {p : Fin N × Fin N} (hp : p ∈ offPairs N) :
    let F := pairEval (pairAdj μ b) p
    Integrable F (sameProd μ N) ∧ (∫ Z, F Z ∂sameProd μ N) = 0 ∧
    (∫ Z, |F Z| ∂sameProd μ N) ≤ 2*∫ z, |Function.uncurry b z| ∂μ.prod μ := by
  intro F
  let B := fun z => Function.uncurry b z - pairMean μ b
  let π := fun Z : Config d N => (Z p.1, Z p.2)
  have hmp : MeasurePreserving π (sameProd μ N) (μ.prod μ) :=
    Triple.mp_pair (fun _ => μ) (mem_offPairs.mp hp)
  have hi : Integrable B (μ.prod μ) := hb.sub (integrable_const _)
  refine ⟨hmp.integrable_comp_of_integrable hi,?_,?_⟩
  · have he := integral_map (μ := sameProd μ N) hmp.measurable.aemeasurable
      (f := B) (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hmp.map_eq] at he
    change (∫ Z, B (π Z) ∂sameProd μ N) = 0
    rw [← he]
    unfold B
    rw [integral_sub hb (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  · have he := integral_map (μ := sameProd μ N) hmp.measurable.aemeasurable
      (f := fun x => |B x|) (by rw [hmp.map_eq]; exact hi.abs.aestronglyMeasurable)
    rw [hmp.map_eq] at he
    change (∫ Z, |B (π Z)| ∂sameProd μ N) ≤ _
    rw [← he]
    refine le_trans (integral_mono hi.abs (hb.abs.add (integrable_const |pairMean μ b|))
      (fun z => abs_sub _ _)) ?_
    simp only [Pi.add_apply]
    rw [integral_add hb.abs (integrable_const _),integral_const,probReal_univ,one_smul,two_mul]
    exact add_le_add le_rfl (by simpa only [pairMean,Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ.prod μ) (Function.uncurry b)))

#print axioms pairAdj_int
end KineticRiesz.Pro.MainC.Equal

-- MainCSameL1.lean
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Pro.Class
variable {d N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
  {b a : Phase d → Phase d → ℝ}

lemma sameDev_l1 (hN : 2 ≤ N) (hb : Integrable (Function.uncurry b) (μ.prod μ)) :
    Integrable (sameDev (N := N) μ b) (sameProd μ N) ∧
    (∫ Z, |sameDev μ b Z| ∂sameProd μ N) ≤ 4 * ∫ z, |Function.uncurry b z| ∂μ.prod μ := by
  let S := offPairs N
  let F := pairEval (n := N) (pairAdj μ b)
  let P := sameProd μ N
  have hi (p) (hp : p ∈ S) : Integrable (F p) P := (pairAdj_int μ hb hp).1
  have hd : Integrable (sameDev (N := N) μ b) P := by
    rw [show sameDev (N := N) μ b = _ from funext (sameDev_sum μ hN b)]
    exact (integrable_finsetSum S hi).const_mul _
  refine ⟨hd,?_⟩
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn' := sub_pos.mpr hn
  let L := ∫ z, |Function.uncurry b z| ∂μ.prod μ
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hj (p) (hp : p ∈ S) := (hi p hp).abs
  refine (integral_mono hd.abs ((integrable_finsetSum S hj).const_mul (((N:ℝ)-1)^2)⁻¹)
    (fun Z => ?_)).trans ?_
  · dsimp only
    rw [sameDev_sum μ hN,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (((N:ℝ)-1)^2)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  rw [integral_const_mul,integral_finsetSum S hj,inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ => 2*L) (fun p hp => (pairAdj_int μ hb hp).2.2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,offPairsN,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  change (N:ℝ)*((N:ℝ)-1)*(2*L) ≤ _ * (4*L)
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hN') hn'.le) hL]


omit [IsProbabilityMeasure μ] in
lemma sameDev_sub (hb : Integrable (Function.uncurry b) (μ.prod μ))
    (ha : Integrable (Function.uncurry a) (μ.prod μ)) (Z : Config d N) :
    sameDev μ (fun x y => b x y - a x y) Z = sameDev μ b Z - sameDev μ a Z := by
  have h : pairMean μ (fun x y => b x y - a x y) = pairMean μ b - pairMean μ a :=
    integral_sub hb ha
  simp only [sameDev,h,ustat,Finset.sum_sub_distrib]
  ring

#print axioms sameDev_l1
end KineticRiesz.Pro.MainC.Equal

-- MainCSameL2.lean
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Pro.Class
variable {d N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
  {b a : Phase d → Phase d → ℝ}

lemma sameDev_l2 (hN : 2 ≤ N) (hm : Measurable (Function.uncurry a))
    (ha : ∀ z, |Function.uncurry a z| ≤ (N:ℝ)^(1/4:ℝ)) :
    Integrable (fun Z => sameDev μ a Z ^2) (sameProd μ N) ∧
    (∫ Z, sameDev μ a Z ^2 ∂sameProd μ N) ≤ 256 * ((N:ℝ)^(-1/4:ℝ))^2 := by
  let A := (N:ℝ)^(1/4:ℝ)
  let P := sameProd μ N
  have hi : Integrable (Function.uncurry a) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable A (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact ha x)
  have hm' : |pairMean μ a| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (integrable_const A) (fun x => ?_)).trans (by simp))
    rw [Real.norm_eq_abs]
    exact ha x
  have hh (i j : Fin N) (_ : i ≠ j) (x y) : |pairAdj μ a i j x y| ≤ 2*A := by
    have hxy : |a x y| ≤ A := ha (x,y)
    rw [pairAdj,two_mul]
    exact (abs_sub _ _).trans (add_le_add hxy hm')
  obtain ⟨hi',hB⟩ := pairs_square (fun _ : Fin N => μ) (B := pairAdj μ a)
    (fun _ _ _ => hm.sub measurable_const) hh
    (fun _ hp => (pairAdj_int μ hi hp).2.1)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ)-1 := by linarith
  have hn0 : 0 < (N:ℝ) := by linarith
  simp_rw [sameDev_sum μ hN a,mul_pow]
  refine ⟨hi'.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  have e : (((N:ℝ)-1)^2)^2 ≥ ((N:ℝ)/2)^4 := by
    rw [← pow_mul]; norm_num; gcongr; linarith
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity))
  unfold A
  rw [mul_pow,← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le]
  rw [show (1/4:ℝ)*↑(2:ℕ) = 1 + (-1/4:ℝ)*↑(2:ℕ) by norm_num,Real.rpow_add hn0, Real.rpow_one]
  exact le_of_eq (by ring)
end KineticRiesz.Pro.MainC.Equal

-- MainCSameApprox.lean
namespace KineticRiesz.Pro.MainC.Equal
theorem lint_abs {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → ℝ} (hF : Integrable F ν) :
    ∫⁻ x, ‖F x‖ₑ ∂ν = ENNReal.ofReal (∫ x, |F x| ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hF.abs (Eventually.of_forall (fun _ => abs_nonneg _))]
  simp only [Real.enorm_eq_ofReal_abs]

open KineticRiesz.Pro.Class
variable {d N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
  {b a : Phase d → Phase d → ℝ}

theorem sameDev_approx (hN : 2 ≤ N) (hm : Measurable (Function.uncurry a))
    (ha : ∀ z, |Function.uncurry a z| ≤ (N:ℝ)^(1/4:ℝ))
    (hb : Integrable (Function.uncurry b) (μ.prod μ)) :
    (∫⁻ Z, ‖sameDev μ b Z‖ₑ ∂sameProd μ N) ≤
       4 * eLpNorm (Function.uncurry b - Function.uncurry a) 1 (μ.prod μ) +
       ENNReal.ofReal (257 * (N:ℝ)^(-1/4:ℝ)) := by
  let A := (N:ℝ)^(-1/4:ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hi : Integrable (Function.uncurry a) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact ha x)
  obtain ⟨hdi,_⟩ := sameDev_l1 μ hN hi
  obtain ⟨hji,hj⟩ := sameDev_l2 μ hN hm ha
  have hu : (∫ Z, |sameDev μ a Z| ∂sameProd μ N) ≤ 257 * A := by
    have hx : (∫ Z, |sameDev μ a Z| ∂sameProd μ N) ≤
        ∫ Z, A + A⁻¹ * sameDev μ a Z ^2 ∂sameProd μ N := by
      refine integral_mono hdi.abs ((integrable_const A).add (hji.const_mul _)) ?_
      intro Z
      change |sameDev μ a Z| ≤ A + A⁻¹ * sameDev μ a Z ^2
      rw [← sub_le_iff_le_add',le_inv_mul_iff₀ hA]
      nlinarith [sq_nonneg (|sameDev μ a Z| - A),sq_abs (sameDev μ a Z)]
    rw [integral_add (integrable_const A) (hji.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul] at hx
    refine hx.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by positivity))).trans ?_)
    change A + A⁻¹ * (256*A^2) ≤ 257 * A
    field_simp
    linarith

  let F := fun x y => b x y - a x y
  obtain ⟨hf,hf'⟩ := sameDev_l1 μ hN (b := F) (hb.sub hi)
  rw [lint_abs (sameDev_l1 μ hN hb).1, eLpNorm_one_eq_lintegral_enorm (hb.sub hi).aestronglyMeasurable,
    lint_abs (hb.sub hi), show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by exact mul_nonneg (by norm_num) (integral_nonneg (fun x => abs_nonneg _)))
      (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (integral_mono (sameDev_l1 μ hN hb).1.abs (hf.abs.add hdi.abs) (fun Z => ?_)) ?_
  · simp only [Pi.add_apply,F,sameDev_sub μ hb hi]
    simpa only [sub_add_cancel] using abs_add_le (sameDev μ b Z - sameDev μ a Z) (sameDev μ a Z)
  simp only [Pi.add_apply]
  rw [integral_add hf.abs hdi.abs]
  exact add_le_add hf' hu

#print axioms sameDev_approx
end KineticRiesz.Pro.MainC.Equal

-- MainCSameUI.lean
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Pro.Class
variable {d N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
  {b a : Phase d → Phase d → ℝ}

theorem approx_moment {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → ℝ}
    (hF : AEMeasurable F ν) {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    ∃ G : X → ℝ, (Measurable G ∧ ∀ x, |G x| ≤ A) ∧
      eLpNorm (F - G) 1 ν ≤ ENNReal.ofReal (A^(1-p)) * ∫⁻ x, ‖F x‖ₑ^p ∂ν := by
  let g := hF.mk F
  have hg : Measurable g := hF.measurable_mk
  let G := {x | |g x| ≤ A}.indicator g
  have hG : Measurable G := hg.indicator (measurableSet_le hg.abs measurable_const)
  have h' (x) : |G x| ≤ A := by
    by_cases h : |g x| ≤ A
    · simp [G,h]
    · simp [G,h,hA.le]
  refine ⟨G,⟨hG,h'⟩,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm (hF.aestronglyMeasurable.sub hG.aestronglyMeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hF.ae_eq_mk] with x hx
  change F x = g x at hx
  by_cases h : |g x| ≤ A
  · simp [G,h,hx]
  have hz : G x = 0 := by simp [G,h]
  simp only [Pi.sub_apply,hx,hz,sub_zero,
    Real.enorm_eq_ofReal_abs]
  have hpos : 0 < |g x| := hA.trans (lt_of_not_ge h)
  rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hle := Real.rpow_le_rpow_of_nonpos hA (le_of_not_ge h) (show 1-p ≤ 0 by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (by positivity))
  rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one]
end KineticRiesz.Pro.MainC.Equal
