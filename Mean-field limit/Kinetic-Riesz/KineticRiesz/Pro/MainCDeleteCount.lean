module
public import KineticRiesz.Pro.MainCDelete
public import KineticRiesz.Impl.LaneC.PropGradientTAsmSq

/-! Count the terms meeting one or both deleted labels with the original
normalization retained. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

variable {d N : ℕ}
abbrev Tag (N : ℕ) := Fin N × Fin N

theorem sum_contact_le (p : Tag N) (F : Tag N → ℝ≥0∞) (R : Finset (Tag N))
    {B₁ B₂ : ℝ≥0∞} (hc : ∀ q ∈ R, ¬ Disjoint (pairSet p) (pairSet q))
    (h₁ : ∀ q ∈ R, q ≠ p → q ≠ p.swap → F q ≤ B₁)
    (h₂ : ∀ q ∈ R, (q = p ∨ q = p.swap) → F q ≤ B₂) :
    ∑ q ∈ R, F q ≤ 4*(N:ℝ≥0∞)*B₁+2*B₂ := by
  have hcard := card_filter_not_disjoint_le p R hc
  have hsub : R.filter (fun q => q = p ∨ q = p.swap) ⊆ {p, p.swap} := by
    intro q hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.1 hq).2
  have hs := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at hs
  rw [Fintype.card_fin] at hcard
  calc
    _ ≤ ∑ q ∈ R, (B₁ + if q = p ∨ q = p.swap then B₂ else 0) := by
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with h
      · exact le_add_left (h₂ q hq h)
      · push Not at h; exact le_add_right (h₁ q hq h.1 h.2)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_left (by exact_mod_cast hcard) _)
        (mul_le_mul_left (by exact_mod_cast (show _ ≤ 2 from hs)) _)

def afterTag (p : Tag N) : Finset (Fin N) := Finset.univ \ pairSet p
def contacts (p : Tag N) : Finset (Tag N) :=
  tasmPairs Finset.univ \ tasmPairs (afterTag p)

lemma contacts_spec {p q : Tag N} (hq : q ∈ contacts p) :
    q.1 ≠ q.2 ∧ ¬ Disjoint (pairSet p) (pairSet q) := by
  obtain ⟨hq,hq'⟩ := Finset.mem_sdiff.mp hq
  have hn := (mem_tasmPairs.mp hq).2
  refine ⟨hn.symm,fun hd => hq' (mem_tasmPairs.mpr ⟨⟨?_,?_⟩,hn⟩)⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hd h
      (mem_pairSet.mpr (Or.inl rfl))⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hd h
      (mem_pairSet.mpr (Or.inr rfl))⟩

lemma ordered_delete (p : Tag N) (F : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), F i j) -
    (∑ i ∈ afterTag p, ∑ j ∈ (afterTag p).filter (fun j => j ≠ i), F i j) =
      ∑ q ∈ contacts p, F q.1 q.2 := by
  have hsub : tasmPairs (afterTag p) ⊆ tasmPairs Finset.univ := fun q hq =>
    mem_tasmPairs.mpr ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩,(mem_tasmPairs.mp hq).2⟩
  rw [sum_tasmPairs,sum_tasmPairs,contacts,Finset.sum_sdiff_eq_sub hsub]

end KineticRiesz.Pro.MainC
