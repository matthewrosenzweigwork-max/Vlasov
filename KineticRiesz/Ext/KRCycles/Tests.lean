module
public import KineticRiesz.Ext.KRCycles.Projection
public import KineticRiesz.Ext.KRCycles.Dual
public section
noncomputable section

namespace KRCycles
open MeasureTheory Function Set
open KineticRiesz.Impl.LaneL.Round
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {n N : ℕ}

@[expose] def avg (g : (Fin N → α) → ℝ≥0∞) (x : Fin N → α) :=
  ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
    ∑ τ : Equiv.Perm (Fin N), g (x ∘ τ)

theorem mavg {g : (Fin N → α) → ℝ≥0∞} (hg : Measurable g) : Measurable (avg g) :=
  measurable_const.mul (Finset.measurable_sum _ fun τ _ => hg.comp (mperm τ))

theorem avg_inv (g : (Fin N → α) → ℝ≥0∞) (π : Equiv.Perm (Fin N)) (x : Fin N → α) :
    avg g (x ∘ π) = avg g x := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl

theorem young (x y : ℝ≥0∞) : 2 * (x * y) ≤ y^2 + x^2 := by
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hy]
  apply ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hx hy))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hy, ENNReal.pow_ne_top hx⟩) |>.mp
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top hy) (ENNReal.pow_ne_top hx)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  nlinarith [sq_nonneg (x.toReal-y.toReal)]

theorem young_integral (P : Measure α) [IsProbabilityMeasure P]
    {g L : (Fin N → α) → ℝ≥0∞} (hg : Measurable g) (mL : Measurable L)
    (A : ℝ≥0∞) (π : Equiv.Perm (Fin N)) :
    2 * (A * ∫⁻ y, L y * g (y ∘ π) ∂(Measure.pi fun _ => P)) ≤
      (∫⁻ y, g y ^ 2 ∂(Measure.pi fun _ => P)) +
      A^2 * ∫⁻ y, L y ^ 2 ∂(Measure.pi fun _ => P) := by
  have hπ : Measurable (fun y => g (y ∘ π)) := hg.comp (mperm π)
  have hq : Measurable (fun y => g y ^ 2) := hg.pow_const 2
  have hℓ : Measurable (fun y => L y * g (y ∘ π)) := mL.mul hπ
  rw [← reflabel P π hq, ← lintegral_const_mul _ (mL.pow_const 2),
    ← lintegral_add_left (show Measurable (fun y => g (y ∘ π) ^ 2) from hπ.pow_const _) _,
    ← lintegral_const_mul A hℓ, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc A, ← mul_pow]
  exact young _ _

theorem avg_integral (P : Measure α) [IsProbabilityMeasure P]
    {g L : (Fin N → α) → ℝ≥0∞} (hg : Measurable g) (mL : Measurable L)
    (A : ℝ≥0∞) :
    2 * (A * ∫⁻ y, L y * avg g y ∂(Measure.pi fun _ => P)) ≤
      (∫⁻ y, g y ^ 2 ∂(Measure.pi fun _ => P)) +
      A^2 * ∫⁻ y, L y ^ 2 ∂(Measure.pi fun _ => P) := by
  let w := (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹
  let h (π : Equiv.Perm (Fin N)) y := L y * g (y ∘ π)
  have mh π : Measurable (h π) := mL.mul (hg.comp (mperm _))
  have eq y : L y * avg g y = w * ∑ π, h π y := by
    rw [avg,mul_left_comm,Finset.mul_sum]
  simp_rw [eq]
  rw [lintegral_const_mul w (Finset.measurable_sum _ fun π _ => mh π),
    lintegral_finsetSum _ (fun π _ => mh π), mul_left_comm A w,
    mul_left_comm 2 w, Finset.mul_sum, Finset.mul_sum]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun π _ => young_integral P hg mL A π)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _), one_mul]

theorem avg_bound (P : Measure α) [IsProbabilityMeasure P] (J : Measure (α × α))
    {A m M : ℝ≥0∞} (h : Bounds J P m M) (hm : 1 ≤ m) (hmf : m ≠ ⊤)
    (hM : 1 ≤ M) (hMf : M ≠ ⊤)
    (Q : Measure (Fin (2*n) → α))
    (hQ : Q ≤ A • (Measure.pi (fun _ : Fin n => J)).map pack)
    {g : (Fin (2*n) → α) → ℝ≥0∞} (hg : Measurable g) :
    2 * (∫⁻ x, avg g x ∂Q) ≤ (∫⁻ x, g x ^ 2 ∂(Measure.pi fun _ => P)) +
      A^2 * (m ^ (2*n) * ∏ j ∈ Finset.range n, ((M + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1))) := by
  have : IsFiniteMeasure J := ⟨h.mass.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (orient J) := ⟨(orient_mass h.mass).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨k,hk,hs,hr,hl,he⟩ := h.kernel
  refine (mul_le_mul' le_rfl (lintegral_mono' hQ (le_refl (avg g)))).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map (mavg hg) measurable_pack,
    ← projection J P hk he (mavg hg) (avg_inv g)]
  exact (avg_integral P hg (msym P hk) A).trans (add_le_add le_rfl
    (mul_le_mul' le_rfl (tr6c3a P k hk hs hm hmf hM hMf hr hl n (Fintype.card_fin _))))

end KRCycles
end
