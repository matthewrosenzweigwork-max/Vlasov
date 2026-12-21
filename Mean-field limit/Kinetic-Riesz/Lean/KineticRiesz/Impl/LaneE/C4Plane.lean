module

public import KineticRiesz.Impl.LaneE.C4Equiv
public import KineticRiesz.Impl.LaneA.LemEstTangent

/-!
# th:main approximation chain, C4.2 node H2.inv: invariance of the plane subspaces (source l.5365-5366, 5381-5382)

`{x^(k) = v^(k) = 0}` (i.e. `P_k x = P_k v = 0`, A's LemEst.pvec) is the fixed-point set of the rotation by `π` in the
`k`-th plane (`y ↦ y - 2 P_k y`); by C4Equiv.flow_rot_equivariant it is invariant under the characteristic flow of a
rotation-invariant smooth solution and under any two-sided inverse of it ("in both time directions").
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

variable {d : ℕ}

/-- The rotation by `π` in the `k`-th plane is `y ↦ y - 2 P_k y` (A's LemEst.planeRotation_single). -/
theorem planeRotation_pi_eq {q : ℕ} (hq : 2 * q ≤ d) (k : Fin q) (y : Pos d) :
    planeRotation q hq (Pi.single k Real.pi) y = y - (2 : ℝ) • LaneA.LemEst.pvec hq k y := by
  rw [LaneA.LemEst.planeRotation_single, Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
    show (-1 : ℝ) - 1 = -2 by norm_num, neg_smul, ← sub_eq_add_neg]

theorem planeRotation_pi_eq_self_iff {q : ℕ} (hq : 2 * q ≤ d) (k : Fin q) (y : Pos d) :
    planeRotation q hq (Pi.single k Real.pi) y = y ↔ LaneA.LemEst.pvec hq k y = 0 := by
  rw [planeRotation_pi_eq]
  constructor
  · intro h
    exact (smul_eq_zero.1 (sub_eq_self.1 h)).resolve_left two_ne_zero
  · intro h
    rw [h, smul_zero, sub_zero]

/-- H2.inv (source l.5365-5366): for a rotation-invariant smooth solution the `k`-th plane subspace
`{P_k x = P_k v = 0}` is invariant under the characteristic flow (fixed points of the rotation by `π` in that plane,
C4Equiv.flow_rot_equivariant). -/
theorem flow_plane_invariant {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {q : ℕ}
    {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (k : Fin q) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ z : Phase d,
      LaneA.LemEst.pvec hq k z.1 = 0 → LaneA.LemEst.pvec hq k z.2 = 0 →
      LaneA.LemEst.pvec hq k (Φ t z).1 = 0 ∧ LaneA.LemEst.pvec hq k (Φ t z).2 = 0 := by
  intro t ht z h1 h2
  have hfix : phaseRotation q hq (Pi.single k Real.pi) z = z := by
    simp only [phaseRotation]
    rw [(planeRotation_pi_eq_self_iff hq k z.1).2 h1, (planeRotation_pi_eq_self_iff hq k z.2).2 h2]
  have h := flow_rot_equivariant hs hf hinv hΦ t ht (Pi.single k Real.pi) z
  rw [hfix] at h
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  simp only [phaseRotation] at h1' h2'
  exact ⟨(planeRotation_pi_eq_self_iff hq k _).1 h1'.symm,
    (planeRotation_pi_eq_self_iff hq k _).1 h2'.symm⟩

/-- H2.inv, backward direction: any two-sided inverse of `Φ_t` also preserves the plane subspace. -/
theorem inv_plane_invariant {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {q : ℕ}
    {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (hleft : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, Yi t (Φ t z) = z)
    (hright : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) (k : Fin q) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ w : Phase d,
      LaneA.LemEst.pvec hq k w.1 = 0 → LaneA.LemEst.pvec hq k w.2 = 0 →
      LaneA.LemEst.pvec hq k (Yi t w).1 = 0 ∧ LaneA.LemEst.pvec hq k (Yi t w).2 = 0 := by
  intro t ht w h1 h2
  have hfix : phaseRotation q hq (Pi.single k Real.pi) w = w := by
    simp only [phaseRotation]
    rw [(planeRotation_pi_eq_self_iff hq k w.1).2 h1, (planeRotation_pi_eq_self_iff hq k w.2).2 h2]
  have h := flow_rot_equivariant hs hf hinv hΦ t ht (Pi.single k Real.pi) (Yi t w)
  rw [hright t ht w, hfix] at h
  have hz : phaseRotation q hq (Pi.single k Real.pi) (Yi t w) = Yi t w := by
    rw [← hleft t ht (phaseRotation q hq (Pi.single k Real.pi) (Yi t w)), h]
  have h1' := congrArg Prod.fst hz
  have h2' := congrArg Prod.snd hz
  simp only [phaseRotation] at h1' h2'
  exact ⟨(planeRotation_pi_eq_self_iff hq k _).1 h1', (planeRotation_pi_eq_self_iff hq k _).1 h2'⟩

end KineticRiesz.Impl.LaneE.C4
