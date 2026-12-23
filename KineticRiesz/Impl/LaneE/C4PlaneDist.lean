module

public import KineticRiesz.Impl.LaneE.C4Plane
public import KineticRiesz.Impl.LaneE.C4FlowLip

/-!
# th:main approximation chain, C4.2 node H2.supp: growth of the plane components (source l.5366-5368, 5381-5382)

"By comparison with this subspace the support of `(1 - B_t) U` lies in the union of `|(x^(k), v^(k))| ≤ C_T δ`", and
eq:transverse "follows by the inverse Lipschitz bound and invariance of the same subspaces": a map that preserves
`{P_k x = P_k v = 0}` (C4Plane) and is `C`-Lipschitz (C4FlowLip) moves the plane components by at most `2 C |(P_k x, P_k v)|`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

variable {d : ℕ}

theorem pvec_sub {q : ℕ} (hq : 2 * q ≤ d) (k : Fin q) (y y' : Pos d) :
    LaneA.LemEst.pvec hq k (y - y') = LaneA.LemEst.pvec hq k y - LaneA.LemEst.pvec hq k y' := by
  simp only [LaneA.LemEst.pvec, PiLp.sub_apply, sub_smul]
  abel

theorem pvec_pvec {q : ℕ} (hq : 2 * q ≤ d) (k : Fin q) (y : Pos d) :
    LaneA.LemEst.pvec hq k (LaneA.LemEst.pvec hq k y) = LaneA.LemEst.pvec hq k y := by
  have hAB := LaneA.LemEst.ixA_ne_ixB hq k
  simp [LaneA.LemEst.pvec, PiLp.add_apply, PiLp.smul_apply, hAB, hAB.symm]

/-- A map preserving the `k`-th plane subspace and `C`-Lipschitz moves the plane components by at most
`2 C ‖(P_k x, P_k v)‖`. -/
theorem plane_dist_le {q : ℕ} (hq : 2 * q ≤ d) (k : Fin q) {G : Phase d → Phase d} {C : ℝ}
    (hG : ∀ z : Phase d, LaneA.LemEst.pvec hq k z.1 = 0 → LaneA.LemEst.pvec hq k z.2 = 0 →
      LaneA.LemEst.pvec hq k (G z).1 = 0 ∧ LaneA.LemEst.pvec hq k (G z).2 = 0)
    (hL : ∀ z z', ‖G z - G z'‖ ≤ ‖z - z'‖ * C) (z : Phase d) :
    ‖LaneA.LemEst.pvec hq k (G z).1‖ ≤
        2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ * C) ∧
      ‖LaneA.LemEst.pvec hq k (G z).2‖ ≤
        2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ * C) := by
  set z₀ : Phase d := (z.1 - LaneA.LemEst.pvec hq k z.1, z.2 - LaneA.LemEst.pvec hq k z.2) with hz₀
  have h0 := hG z₀ (by simp only [hz₀, pvec_sub, pvec_pvec, sub_self])
    (by simp only [hz₀, pvec_sub, pvec_pvec, sub_self])
  have hz : z - z₀ = ((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d) := by
    ext <;> simp [hz₀]
  have hLz := hL z z₀
  rw [hz] at hLz
  constructor
  · calc ‖LaneA.LemEst.pvec hq k (G z).1‖
        = ‖LaneA.LemEst.pvec hq k ((G z).1 - (G z₀).1)‖ := by rw [pvec_sub, h0.1, sub_zero]
      _ ≤ 2 * ‖(G z).1 - (G z₀).1‖ := LaneA.LemEst.norm_pvec_le hq k _
      _ ≤ 2 * ‖G z - G z₀‖ := mul_le_mul_of_nonneg_left (norm_fst_le (G z - G z₀)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hLz (by norm_num)
  · calc ‖LaneA.LemEst.pvec hq k (G z).2‖
        = ‖LaneA.LemEst.pvec hq k ((G z).2 - (G z₀).2)‖ := by rw [pvec_sub, h0.2, sub_zero]
      _ ≤ 2 * ‖(G z).2 - (G z₀).2‖ := LaneA.LemEst.norm_pvec_le hq k _
      _ ≤ 2 * ‖G z - G z₀‖ := mul_le_mul_of_nonneg_left (norm_snd_le (G z - G z₀)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hLz (by norm_num)

/-- H2.supp / eq:transverse input (source l.5366-5368, 5381-5382): along the flow of a rotation-invariant smooth solution
with `K`-Lipschitz phase field, the `k`-th plane components grow at most like `2 e^{Kt}` (forward), and the same holds for
any two-sided inverse (backward, "inverse Lipschitz bound and invariance of the same subspaces"). -/
theorem flow_plane_dist {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {q : ℕ}
    {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {Yi : ℝ → Phase d → Phase d} (hleft : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, Yi t (Φ t z) = z)
    (hright : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) (k : Fin q) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ z : Phase d,
      (‖LaneA.LemEst.pvec hq k (Φ t z).1‖ ≤
          2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ *
            Real.exp (K * t)) ∧
        ‖LaneA.LemEst.pvec hq k (Φ t z).2‖ ≤
          2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ *
            Real.exp (K * t))) ∧
      (‖LaneA.LemEst.pvec hq k (Yi t z).1‖ ≤
          2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ *
            Real.exp (K * t)) ∧
        ‖LaneA.LemEst.pvec hq k (Yi t z).2‖ ≤
          2 * (‖((LaneA.LemEst.pvec hq k z.1, LaneA.LemEst.pvec hq k z.2) : Phase d)‖ *
            Real.exp (K * t))) := by
  intro t ht z
  exact ⟨plane_dist_le hq k (flow_plane_invariant hs hf hinv hΦ k t ht) (flow_lip hΦ hV t ht) z,
    plane_dist_le hq k (inv_plane_invariant hs hf hinv hΦ hleft hright k t ht)
      (invflow_lip hΦ hV hright t ht) z⟩

end KineticRiesz.Impl.LaneE.C4
