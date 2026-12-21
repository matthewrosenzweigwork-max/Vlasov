module
public import KineticRiesz.Ext.KRTagMoment.Cost
public import KineticRiesz.Ext.KRTag.ImpulseCont
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
variable {U A D B : ℝ → E}

structure ShellLaw (T : ℝ) (U A D B : ℝ → E) : Prop where
  hi : IntervalIntegrable U volume 0 T
  ha : IntervalIntegrable A volume 0 T
  hd : IntervalIntegrable D volume 0 T
  eq : ∀ t ∈ Icc (0:ℝ) T, (∫ s in (0:ℝ)..t, U s) =
    B t + (∫ s in (0:ℝ)..t, A s) - (∫ s in (0:ℝ)..t, D s)

omit [NormedSpace ℝ E] in
lemma on_part {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hu : IntervalIntegrable U volume 0 T) : IntervalIntegrable U volume 0 t :=
  hu.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2)

theorem ShellLaw.scale (h : ShellLaw T U A D B) (c : ℝ) :
    ShellLaw T (fun s => c • U s) (fun s => c • A s) (fun s => c • D s) (fun s => c • B s) := by
  refine ⟨h.hi.smul c,h.ha.smul c,h.hd.smul c,fun t ht => ?_⟩
  simp only [intervalIntegral.integral_smul,h.eq t ht,smul_sub,smul_add]

theorem ShellLaw.sum {ι : Type} (S : Finset ι) {U A D B : ι → ℝ → E}
    (h : ∀ j ∈ S, ShellLaw T (U j) (A j) (D j) (B j)) :
    ShellLaw T (fun s => ∑ j ∈ S, U j s) (fun s => ∑ j ∈ S, A j s)
      (fun s => ∑ j ∈ S, D j s) (fun s => ∑ j ∈ S, B j s) := by
  constructor
  · have hint := IntervalIntegrable.sum S (fun j hj => (h j hj).hi)
    simp only [← Finset.sum_apply]
    exact hint
  · have hint := IntervalIntegrable.sum S (fun j hj => (h j hj).ha)
    simp only [← Finset.sum_apply]
    exact hint
  · have hint := IntervalIntegrable.sum S (fun j hj => (h j hj).hd)
    simp only [← Finset.sum_apply]
    exact hint
  intro t ht
  rw [intervalIntegral.integral_finsetSum (fun j hj => on_part ht (h j hj).hi),
    intervalIntegral.integral_finsetSum (fun j hj => on_part ht (h j hj).ha),
    intervalIntegral.integral_finsetSum (fun j hj => on_part ht (h j hj).hd),
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j hj => (h j hj).eq t ht)

private lemma int_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {c : ℝ → ℝ≥0∞}
    (hc : ∀ s, ‖U s‖ₑ ≤ c s) :
    ‖∫ s in (0:ℝ)..t, U s‖ₑ ≤ ∫⁻ s in Icc (0:ℝ) T, c s := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact (enorm_integral_le_lintegral_enorm U).trans
    ((lintegral_mono hc).trans (lintegral_mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))

theorem ShellLaw.bound {F G : ℝ → E} (h : ShellLaw T U A D B)
    (hF : Continuous F) (hG : Continuous G)
    {c r q : ℝ → ℝ≥0∞} (hr : Measurable r)
    (hB : ∀ s, ‖B s‖ₑ ≤ c s)
    (hAD : ∀ s, ‖A s - D s‖ₑ ≤ c s)
    (hR : ∀ s, ‖F s - G s - U s‖ₑ ≤ r s + q s)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ‖(∫ s in (0:ℝ)..t, F s) - (∫ s in (0:ℝ)..t, G s)‖ₑ ≤
      c t + ((∫⁻ s in Icc (0:ℝ) T, c s) +
        ((∫⁻ s in Icc (0:ℝ) T, r s) + (∫⁻ s in Icc (0:ℝ) T, q s))) := by
  have he : (∫ s in (0:ℝ)..t, F s) - (∫ s in (0:ℝ)..t, G s) =
      B t + ((∫ s in (0:ℝ)..t, A s - D s) + (∫ s in (0:ℝ)..t, F s - G s - U s)) := by
    rw [intervalIntegral.integral_sub (on_part ht h.ha) (on_part ht h.hd),
      intervalIntegral.integral_sub (f:=fun s => F s - G s) ((hF.sub hG).intervalIntegrable _ _) (on_part ht h.hi),
      intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
      h.eq t ht]
    abel
  rw [he,← lintegral_add_left hr]
  exact (enorm_add_le _ _).trans (add_le_add (hB t)
    ((enorm_add_le _ _).trans (add_le_add
      (int_bound (U:=fun s => A s-D s) ht hAD)
      (int_bound (U:=fun s => F s-G s-U s) ht hR))))

#print axioms ShellLaw.bound
#print axioms ShellLaw.sum
end KineticRiesz.Pro.Tagged
