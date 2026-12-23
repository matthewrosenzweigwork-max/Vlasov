module
public import KineticRiesz.Ext.KRCycles.Coords
public import KineticRiesz.Ext.KRCycles.Swaps
public section
noncomputable section
namespace KRCycles
open MeasureTheory Function
open KineticRiesz.Impl.LaneL.Round
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {n N : ℕ}

theorem mperm (π : Equiv.Perm (Fin N)) :
    Measurable (fun y : Fin N → α => y ∘ π) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (π i)

theorem reflabel (P : Measure α) [IsProbabilityMeasure P] (π : Equiv.Perm (Fin N))
    {g : (Fin N → α) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g (y ∘ π) ∂(Measure.pi fun _ => P)) = ∫⁻ y, g y ∂(Measure.pi fun _ => P) := by
  rw [← lintegral_map hg (mperm π)]
  exact congrArg (fun μ => ∫⁻ y, g y ∂μ) (mp_perm P π)

theorem edge_integral (J : Measure (α × α)) [IsFiniteMeasure J] (P : Measure α)
    [IsProbabilityMeasure P] {k : α → α → ℝ≥0∞}
    (hk : Measurable (uncurry k)) (he : J = (P.prod P).withDensity (uncurry k))
    {g : (Fin (2*n) → α) → ℝ≥0∞} (hg : Measurable g)
    (hi : ∀ (π : Equiv.Perm (Fin (2*n))) x, g (x ∘ π) = g x)
    (s : Fin (2*n) → Fin (2*n)) (hs : s ∈ matchings Finset.univ) :
    (∫⁻ y, edgeProd Finset.univ s (fun _ => k) y * g y ∂(Measure.pi fun _ => P)) =
    ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => J) := by
  obtain ⟨π,hπ⟩ := edge_repr (α := α) s hs
  have me : Measurable (fun y => edgeProd Finset.univ s (fun _ => k) y * g y) :=
    (measurable_edgeProd _ _ (fun _ => hk)).mul hg
  rw [← reflabel P π.symm me]
  have me' : Measurable (fun y => edgeProd Finset.univ s (fun _ => k) (y ∘ π.symm) * g (y ∘ π.symm)) :=
    me.comp (mperm _)
  have mp := lintegral_map me' measurable_pack (μ := Measure.pi (fun _ : Fin n => P.prod P))
  rw [mp_pack] at mp
  have mk : Measurable (fun x : Fin n → α × α => ∏ i, uncurry k (x i)) :=
    Finset.measurable_prod _ fun i _ => hk.comp (measurable_pi_apply i)
  have gp : Measurable (fun x => g (pack x)) := hg.comp measurable_pack
  rw [mp, pi_weight _ _ _ hk he, lintegral_withDensity_eq_lintegral_mul _ mk gp]
  refine lintegral_congr fun x => ?_
  simp [hi, hπ, uncurry]

theorem msym (P : Measure α) {k : α → α → ℝ≥0∞} (hk : Measurable (uncurry k)) :
    Measurable (symDens (ι := Fin N) P k) := by
  unfold symDens
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    measurable_edgeProd _ _ (fun _ => hk))

theorem projection (J : Measure (α × α)) [IsFiniteMeasure J] [IsFiniteMeasure (orient J)]
    (P : Measure α) [IsProbabilityMeasure P] {k : α → α → ℝ≥0∞}
    (hk : Measurable (uncurry k)) (he : orient J = (P.prod P).withDensity (uncurry k))
    {g : (Fin (2*n) → α) → ℝ≥0∞} (hg : Measurable g)
    (hi : ∀ (π : Equiv.Perm (Fin (2*n))) x, g (x ∘ π) = g x) :
    (∫⁻ y, symDens P k y * g y ∂(Measure.pi fun _ => P)) =
    ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => J) := by
  let U := (Finset.univ : Finset (Fin (2*n)))
  let F (s : Fin (2*n) → Fin (2*n)) y := edgeProd U s (fun _ => k) y * g y
  have mF s : Measurable (F s) := (measurable_edgeProd _ _ (fun _ => hk)).mul hg
  have mS : Measurable (fun y => ∑ s ∈ matchings U, F s y) :=
    Finset.measurable_sum _ (fun s _ => mF s)
  have eq y : symDens P k y * g y = ((matchings U).card : ℝ≥0∞)⁻¹ *
      ∑ s ∈ matchings U, F s y := by
    rw [symDens, mul_assoc, Finset.sum_mul]
  have hp : 0 < (matchings U).card :=
    (Finset.prod_pos (s := Finset.range n) (f := fun j => 2*j+1) fun j _ => by omega).trans_le
      (c3a_card_ge n U (by simp [U]))
  have h0 : ((matchings U).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  simp_rw [eq]
  rw [lintegral_const_mul _ mS, lintegral_finsetSum (f := F) _ (fun s _ => mF s)]
  have hc : (∑ s ∈ matchings U, ∫⁻ y, F s y ∂(Measure.pi fun _ => P)) =
      ∑ _s ∈ matchings U, ∫⁻ x, g (pack x) ∂(Measure.pi fun _ : Fin n => orient J) :=
    Finset.sum_congr rfl fun s hs => edge_integral _ _ hk he hg hi s hs
  rw [hc, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul, integral_flip J hg hi]

end KRCycles
end
