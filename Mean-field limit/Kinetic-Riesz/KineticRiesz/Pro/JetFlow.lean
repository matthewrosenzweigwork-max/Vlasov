module
public import KineticRiesz.Pro.JetTime
public import KineticRiesz.Pro.JetComposition

/-! Mixed time and position derivatives, including one-sided derivatives at the endpoints. -/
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

theorem packet_joint (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pos d => rieszFieldSmooth s (f p.1) p.2) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase d => Φ p.1 p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨E,he,hE⟩ := field_time_class hs hT hf
  obtain ⟨X,hX,heX⟩ := joint_extension hs hT hf hΦ
  refine ⟨(contDiffOn_infty_of_TD hT hE).congr (fun p hp => ?_), ?_⟩
  · simp only [he _ hp.1]
  have hD : Dt 0 T X (fun t z => ((X t z).2,κ • E t (X t z).1)) := by
    intro t ht z
    have h := hΦ.2 z t ht
    simp only [add_zero,heX t ht,← he t ht] at h
    exact h.congr (fun u hu => by rw [heX u hu]) (by rw [heX t ht])
  have hx : ∀ n, TD 0 T ∅ n X := by
    intro n
    induction n with
    | zero => exact ⟨hX,fun m hm => absurd hm (notMem_empty m)⟩
    | succ n ih =>
      refine ⟨hX,fun m hm => absurd hm (notMem_empty m),_,hD,?_⟩
      exact (ih.clm_left (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).prodMk
        ((td_composition n (hE n) (ih.clm_left (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))).clm_left
          (κ • ContinuousLinearMap.id ℝ (Pos d)))
  exact (contDiffOn_infty_of_TD hT hx).congr (fun p hp => congrFun (heX _ hp.1) p.2)

#print axioms packet_joint
end KineticRiesz.Impl.LaneH.Packet
