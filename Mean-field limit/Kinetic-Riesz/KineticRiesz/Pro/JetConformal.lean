module
public import KineticRiesz.Pro.JetFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Joint smoothness in conformal coordinates up to each finite terminal time. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.LocalLimit KineticRiesz.Impl.LaneD.JointCont
variable {s κ T U : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem conformal_time {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h1 : U < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => confT p.1) (Icc 0 U ×ˢ univ) :=
  contDiffOn_fst.div (contDiffOn_const.sub contDiffOn_fst)
    (fun _ hp => (sub_pos.mpr (hp.1.2.trans_lt h1)).ne')

theorem conformal_joint (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (h1 : U < 1) (hTU : confT U ≤ T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pos d => confE s f p.1 p.2) (Icc 0 U ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase d => shearedY Φ p.1 p.2) (Icc 0 U ×ˢ univ) := by
  obtain ⟨hE,hX⟩ := packet_joint hs hT hf hΦ
  constructor
  · have ha : ContDiffOn ℝ ∞ (fun p : ℝ × Pos d => 1 - p.1) (Icc 0 U ×ˢ univ) :=
      contDiffOn_const.sub contDiffOn_fst
    have hp : ∀ p ∈ Icc 0 U ×ˢ (univ : Set (Pos d)), 0 < 1 - p.1 :=
      fun _ hp => sub_pos.mpr (hp.1.2.trans_lt h1)
    have hr : ContDiffOn ℝ ∞ (fun p : ℝ × Pos d => (1 - p.1)^(s+1)) (Icc 0 U ×ˢ univ) :=
      fun p h => ((contDiffAt_const.sub contDiffAt_fst).rpow_const_of_ne (hp p h).ne').contDiffWithinAt
    have hx := (ha.inv (fun p h => (hp p h).ne')).smul contDiffOn_snd
    have hh := hE.comp ((conformal_time h1).prodMk hx)
      (fun _ h => ⟨maps_confT h1 hTU h.1,mem_univ _⟩)
    refine ((hr.inv (fun p h => (Real.rpow_pos_of_pos (hp p h) _).ne')).smul hh).congr ?_
    intro p h
    exact field_dilation_identity (Or.inl hs) hf (maps_confT h1 hTU h.1) (hp p h) p.2
  · have hS : ContDiff ℝ ∞ (fun p : ℝ × Phase d => packetShear p.2) :=
      contDiff_snd.fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd)
    have hh := hX.comp ((conformal_time h1).prodMk hS.contDiffOn)
      (fun _ h => ⟨maps_confT h1 hTU h.1,mem_univ _⟩)
    exact (contDiffOn_const.sub contDiffOn_fst).smul hh.fst

#print axioms conformal_joint
end KineticRiesz.Impl.LaneH.Packet
