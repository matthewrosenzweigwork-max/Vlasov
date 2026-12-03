import Mathlib

/-!
# The regularized power `Θ_ε(r) = (r²+ε²)^{q/2} − ε^q` (`hier_smooth_regularity`, the corresponding source passage)

The convex `C³` test function used to derive the weighted `L^q` identity from the energy identity
`energy_identity_marked` (`Θ_ε`, then `ε → 0`): smooth for `ε > 0`, `Θ_ε(0) = 0`, convex for
`q ≥ 2` in the tangent form required by `energy_identity_cut`, explicit derivative.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set

/-- The regularized power `Θ_ε(r) = (r²+ε²)^{q/2} − ε^q`. -/
noncomputable def thetaEps (q ε : ℝ) (r : ℝ) : ℝ := (r ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q

theorem contDiff_thetaEps {q ε : ℝ} (hε : 0 < ε) (n : WithTop ℕ∞) :
    ContDiff ℝ n (thetaEps q ε) := by
  unfold thetaEps
  refine ContDiff.sub ?_ contDiff_const
  refine ContDiff.rpow_const_of_ne (by fun_prop) fun r => by positivity

theorem thetaEps_zero {q ε : ℝ} (hε : 0 < ε) : thetaEps q ε 0 = 0 := by
  unfold thetaEps
  rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
  have : ((2 : ℕ) : ℝ) * (q / 2) = q := by push_cast; ring
  rw [this]; simp

theorem hasDerivAt_thetaEps {q ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (thetaEps q ε) (q * r * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1)) r := by
  have h0 : 0 < r ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const (ε ^ 2)
  have := (h1.rpow_const (p := q / 2) (Or.inl h0.ne')).sub_const (ε ^ q)
  have e : (2 * r * (q / 2) * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1)) =
      q * r * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1) := by ring
  rw [← e]
  exact this

theorem deriv_thetaEps {q ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (thetaEps q ε) r = q * r * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1) :=
  (hasDerivAt_thetaEps hε r).deriv

/-- Convexity of `Θ_ε` for `q ≥ 2`. -/
theorem convexOn_thetaEps {q ε : ℝ} (hq : 2 ≤ q) :
    ConvexOn ℝ univ (thetaEps q ε) := by
  have hg : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x ^ (q / 2)) :=
    convexOn_rpow (by linarith)
  have hf : ConvexOn ℝ (univ : Set ℝ) (fun r : ℝ => r ^ 2 + ε ^ 2) :=
    (Even.convexOn_pow (by decide : Even 2)).add_const (ε ^ 2)
  have himg : (fun r : ℝ => r ^ 2 + ε ^ 2) '' univ ⊆ Ici 0 := by
    rintro _ ⟨r, -, rfl⟩; exact add_nonneg (sq_nonneg r) (sq_nonneg ε)
  have hconv : Convex ℝ ((fun r : ℝ => r ^ 2 + ε ^ 2) '' univ) := by
    have : (fun r : ℝ => r ^ 2 + ε ^ 2) '' univ = Ici (ε ^ 2) := by
      ext y
      constructor
      · rintro ⟨r, -, rfl⟩; simp only [mem_Ici]; nlinarith [sq_nonneg r]
      · intro hy
        refine ⟨Real.sqrt (y - ε ^ 2), mem_univ _, ?_⟩
        simp only [mem_Ici] at hy
        simp only
        rw [Real.sq_sqrt (by linarith)]; ring
    rw [this]; exact convex_Ici _
  have hmono : MonotoneOn (fun x : ℝ => x ^ (q / 2)) ((fun r : ℝ => r ^ 2 + ε ^ 2) '' univ) :=
    fun x hx y hy hxy => Real.rpow_le_rpow (himg hx) hxy (by linarith)
  have h := (hg.subset himg hconv).comp hf hmono
  have := h.add (convexOn_const (-(ε ^ q)) convex_univ)
  convert this using 1
  funext r
  simp [thetaEps, sub_eq_add_neg]

/-- The tangent form of convexity required by `energy_identity_cut`. -/
theorem thetaEps_tangent {q ε : ℝ} (hε : 0 < ε) (hq : 2 ≤ q) (a b : ℝ) :
    thetaEps q ε a + deriv (thetaEps q ε) a * (b - a) ≤ thetaEps q ε b := by
  have hc := convexOn_thetaEps (q := q) (ε := ε) hq
  have hd := hasDerivAt_thetaEps (q := q) hε a
  rw [deriv_thetaEps hε]
  rcases lt_trichotomy a b with h | h | h
  · have := hc.le_slope_of_hasDerivAt (mem_univ a) (mem_univ b) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_of_hasDerivWithinAt_Iio (mem_univ b) (mem_univ a) h hd.hasDerivWithinAt
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

open Filter Topology

/-- `Θ_ε(r) → r^q` as `ε → 0` for `r ≥ 0`, `q > 0`. -/
theorem tendsto_thetaEps {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => thetaEps q ε r) (𝓝 0) (𝓝 (r ^ q)) := by
  have h1 : Continuous fun ε : ℝ => (r ^ 2 + ε ^ 2) ^ (q / 2) :=
    (by fun_prop : Continuous fun ε : ℝ => r ^ 2 + ε ^ 2).rpow_const fun _ => Or.inr (by positivity)
  have h2 : ContinuousAt (fun ε : ℝ => ε ^ q) 0 := Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
  have h3 := h1.continuousAt.tendsto.sub h2.tendsto
  have e : (r ^ 2 + (0 : ℝ) ^ 2) ^ (q / 2) - (0 : ℝ) ^ q = r ^ q := by
    rw [zero_pow two_ne_zero, add_zero, Real.zero_rpow hq.ne', sub_zero, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr]
    congr 1; push_cast; ring
  rw [e] at h3
  exact h3

end TerminalFieldCoulomb.Hierarchy
