module
public import KineticRiesz.Ext.KRCycles.Pack
public import KineticRiesz.Ext.KRCycles.Pair

public section
noncomputable section
namespace KRCycles
open Set MeasureTheory Function
open scoped ENNReal
variable {α : Type*} {n : ℕ}

@[expose] def flip (b : Bool) (z : α × α) := if b then z.swap else z

theorem pack_flip (b : Fin n → Bool) :
    ∃ π : Equiv.Perm (Fin (2*n)), ∀ x : Fin n → α × α,
      pack (fun i => flip (b i) (x i)) = pack x ∘ π := by
  let f (z : Fin 2 × Fin n) : Fin 2 × Fin n :=
    (if b z.2 then (if z.1 = 0 then 1 else 0) else z.1, z.2)
  have hf : Involutive f := by
    rintro ⟨a,i⟩
    cases hb : b i <;> fin_cases a <;> simp [f,hb]
  let e := (finProdFinEquiv.symm.trans (hf.toPerm)).trans finProdFinEquiv
  refine ⟨e, fun x => ?_⟩
  ext j
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  change pack _ _ = pack x (finProdFinEquiv (f (finProdFinEquiv.symm _)))
  rw [Equiv.symm_apply_apply]
  cases hb : b i <;> fin_cases a <;> simp [f,hb,flip]

variable [MeasurableSpace α]

theorem mk_flip (b : Bool) : Measurable (flip (α := α) b) := by
  cases b
  · exact measurable_id
  · exact measurable_swap

theorem measurable_flip (b : Fin n → Bool) :
    Measurable (fun x : Fin n → α × α => fun i => flip (b i) (x i)) :=
  measurable_pi_iff.mpr fun i => (mk_flip (b i)).comp (measurable_pi_apply i)

theorem orient_pi (J : Measure (α × α)) [IsFiniteMeasure J]
    [IsFiniteMeasure (orient J)] :
    Measure.pi (fun _ : Fin n => orient J) =
    ((2 : ℝ≥0∞)⁻¹)^n • ∑ b : Fin n → Bool,
      (Measure.pi (fun _ : Fin n => J)).map (fun x i => flip (b i) (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  have h (b : Fin n → Bool) :
      (Measure.pi (fun _ : Fin n => J)).map (fun x i => flip (b i) (x i)) (univ.pi s) =
      ∏ i : Fin n, J ((flip (b i)) ⁻¹' (s i)) := by
    rw [Measure.map_apply (measurable_flip b) (MeasurableSet.univ_pi hs)]
    exact Measure.pi_pi (fun _ => J) (fun i => (flip (b i)) ⁻¹' (s i))
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i b => J ((flip b) ⁻¹' (s i)))]
  have h' (i) : orient J (s i) = (2 : ℝ≥0∞)⁻¹ * ∑ b : Bool, J ((flip b) ⁻¹' (s i)) := by
    rw [orient, Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.map_apply measurable_swap (hs i)]
    simp [add_comm]
    rfl
  simp_rw [h']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integral_flip (J : Measure (α × α)) [IsFiniteMeasure J]
    [IsFiniteMeasure (orient J)] {g : (Fin (2*n) → α) → ℝ≥0∞}
    (hg : Measurable g) (hi : ∀ (π : Equiv.Perm (Fin (2*n))) x, g (x ∘ π) = g x) :
    ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => orient J) =
    ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => J) := by
  rw [orient_pi, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  have h (b : Fin n → Bool) :
      (∫⁻ x, g (pack x) ∂((Measure.pi fun _ : Fin n => J).map
        (fun x i => flip (b i) (x i)))) =
      ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => J) := by
    rw [lintegral_map (show Measurable (fun x => g (pack x)) from hg.comp measurable_pack)
      (measurable_flip b)]
    obtain ⟨π,e⟩ := pack_flip (α := α) b
    exact lintegral_congr fun x => by rw [e x, hi]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

end KRCycles
end
