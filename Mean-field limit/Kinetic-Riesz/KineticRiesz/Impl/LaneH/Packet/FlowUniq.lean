module

public import KineticRiesz.Impl.LaneD.LocalKappaFlow

/-! # Lane H checked helper: lem:packet P24c (uniqueness of the characteristic flow of a smooth solution)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P24 (the flow relations behind
"follow from uniqueness and time reversal", l.7605-7606).
* `charFlow_eq`: two characteristic flows of the same smooth solution on `[a,b] ∋ 0` agree on `[a,b]`.
Proof: the kinetic field `(x,v) ↦ (v, κ F[f(projIcc t)](x))` is globally Lipschitz uniformly in `t`
(staged `LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth`, `k = 1`); staged
`LaneD.LocalKappa.eqOn_of_hasDerivWithinAt` (Picard-Lindelöf uniqueness). No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory KineticRiesz
open scoped NNReal

variable {d : ℕ}

theorem charFlow_eq {s κ a b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hab : a ≤ b)
    (ha : a ≤ 0) (hb : 0 ≤ b) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f a b Φ) (hΨ : IsSmoothCharFlow s κ f a b Ψ) :
    ∀ t ∈ Icc a b, Φ t = Ψ t := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  let φ : Icc a b → Phase d → ℝ := fun i => f i
  have hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i) := fun i =>
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec 1
  have hLip : ∀ i, LipschitzWith (Real.toNNReal B) (rieszFieldSmooth s (φ i)) := fun i => by
    have hc := KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hφ hdec i
    refine lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) (fun x => ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
    exact le_max_of_le_left (hB i x)
  let v : ℝ → Phase d → Phase d := fun t p => (p.2, κ • rieszFieldSmooth s (φ (projIcc a b hab t)) p.1)
  have hv : ∀ t, LipschitzWith (max 1 (‖κ‖₊ * (Real.toNNReal B * 1))) (v t) := fun t =>
    LipschitzWith.prodMk LipschitzWith.prod_snd
      ((lipschitzWith_smul κ).comp ((hLip _).comp LipschitzWith.prod_fst))
  have hvf : ∀ u ∈ Icc a b, ∀ p : Phase d, v u p = (p.2, κ • rieszFieldSmooth s (f u) p.1) := by
    intro u hu p
    simp only [v, φ, projIcc_of_mem hab hu]
  intro t ht
  funext z
  refine KineticRiesz.Impl.LaneD.LocalKappa.eqOn_of_hasDerivWithinAt hv ha hb
    (f := fun u => Φ u z) (g := fun u => Ψ u z) (fun u hu => ?_) (fun u hu => ?_)
    (by simp only [hΦ.1 z, hΨ.1 z]) ht
  · rw [hvf u hu]
    simpa using hΦ.2 z u hu
  · rw [hvf u hu]
    simpa using hΨ.2 z u hu

end KineticRiesz.Impl.LaneH.Packet
