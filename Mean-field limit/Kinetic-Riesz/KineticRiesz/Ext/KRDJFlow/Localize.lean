module

public import KineticRiesz.Ext.KRDJFlow.Basic

/-! Local separation for transporting arbitrary tests through the truncated system. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}


def sepZone (R : ℝ) : Set (Config d N) :=
  {z | ∀ i j, i ≠ j → 2 < R * ‖(z i).1 - (z j).1‖}

theorem isOpen_sepZone (R : ℝ) : IsOpen (sepZone (d := d) (N := N) R) := by
  simp only [sepZone, setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (by fun_prop)

theorem sepZone_eq {R : ℝ} (hR : 0 < R) (c : ℝ) (K : Pos d → Pos d)
    {z : Config d N} (hz : z ∈ sepZone R) :
    pairField c (truncK R K) z = pairField c K z :=
  pairField_truncK_eq hR c K (fun i j hij => (hz i j hij).le)

theorem sepZone_noCollision {R : ℝ} {z : Config d N} (hz : z ∈ sepZone R) : NoCollision z :=
  isSep_noCollision (R := R) (fun i j hij => (hz i j hij).le)

namespace GlobalFlow
variable {V : Config d N → Config d N} (X : GlobalFlow V)

def safe (R T : ℝ) : Set (Config d N) :=
  {z | ∀ t ∈ Icc 0 T, X.X t z ∈ sepZone R}

theorem isOpen_safe (R T : ℝ) : IsOpen (X.safe R T) := by
  refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
  have hsub : Icc (0 : ℝ) T ×ˢ ({z} : Set (Config d N)) ⊆
      (fun p : ℝ × Config d N => X.X p.1 p.2) ⁻¹' sepZone R := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change y = z at hy
    subst y
    exact hz t ht
  obtain ⟨U,W,_,hW,hU,hzW,hUW⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    ((isOpen_sepZone _).preimage X.continuous) hsub
  exact ⟨W, fun x hx t ht => hUW (a := (t,x)) ⟨hU ht,hx⟩, hW, hzW rfl⟩

theorem test_localize {ψ : Config d N → ℝ} {R T : ℝ} (hT : 0 ≤ T)
    (hc : HasCompactSupport ψ) (hψ : tsupport ψ ⊆ X.safe R T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport (X.test ψ), p.1 ∈ Icc (-δ) (T + δ) →
      p.2 ∈ sepZone R := by
  have hsub : Icc (0 : ℝ) T ×ˢ tsupport ψ ⊆
      (fun p : ℝ × Config d N => X.X p.1 p.2) ⁻¹' sepZone R :=
    fun p hp => hψ hp.2 p.1 hp.1
  obtain ⟨U,W,hUo,_,hU,hW,hUW⟩ := generalized_tube_lemma isCompact_Icc hc.isCompact
    ((isOpen_sepZone _).preimage X.continuous) hsub
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hU (left_mem_Icc.mpr hT)))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hU (right_mem_Icc.mpr hT)))
  let δ := min a b / 2
  have haδ : δ < a := by unfold δ; linarith [min_le_left a b]
  have hbδ : δ < b := by unfold δ; linarith [min_le_right a b]
  refine ⟨δ,by unfold δ; positivity,fun p hp ht => ?_⟩
  have htime : p.1 ∈ U := by
    by_cases h : p.1 < 0
    · apply ha'
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h]
      linarith [ht.1]
    by_cases h' : T < p.1
    · apply hb'
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
      linarith [ht.2]
    exact hU ⟨le_of_not_gt h, le_of_not_gt h'⟩
  have hh : X.X p.1 (X.X (-p.1) p.2) ∈ sepZone R :=
    hUW (a := (p.1,X.X (-p.1) p.2)) ⟨htime,hW (X.test_support ψ hp)⟩
  rwa [X.inverse'] at hh

#print axioms isOpen_safe
#print axioms test_localize
end GlobalFlow
end KineticRiesz.Pro.DJ
