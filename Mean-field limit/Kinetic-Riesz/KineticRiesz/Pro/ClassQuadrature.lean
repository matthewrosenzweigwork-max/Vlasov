module
public import KineticRiesz.Pro.ClassCenter
public import KineticRiesz.Pro.ClassEvents

/-! Superpolynomial quadrature error for ordinary representative grids. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s β η lam A : ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

lemma cube_numeric (q : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hβ : A < β) (hs : 0 ≤ s) (L : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ m D : ℝ, n ^ β / 2 ≤ m → n ^ (-A) ≤ D →
      C * D ^ (-(s + 1)) * ((1 + 2 * Real.exp (-(c*m*D)) /
        (1 - Real.exp (-(c*m*D)))) ^ q - 1) ≤ n ^ (-L) := by
  have hp : 0 < β - A := sub_pos.mpr hβ
  have hp' : 0 < c / 2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ), ThClassFbAsym.ev_mul_rpow_le_exp hp hp' 4 0,
    ThClassFbAsym.ev_mul_rpow_le_exp hp hp' (C * (3 * q * 2 ^ q)) (A * (s+1) + L)]
    with n hn h4 hpow
  intro m D hm hD
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have he : Real.exp (c/2 * n ^ (β - A)) ≤ Real.exp (c*m*n ^ (-A)) := by
    rw [sub_eq_add_neg, Real.rpow_add hn]
    apply Real.exp_le_exp.mpr
    calc c / 2 * (n ^ β * n ^ (-A)) = c * (n ^ β / 2) * n ^ (-A) := by ring
         _ ≤ _ := by gcongr
  rw [Real.rpow_zero, mul_one] at h4
  have he' : Real.exp (-(2 * (c*m) * n ^ (-A) / 2)) ≤ 1 / 4 := by
    rw [show 2 * (c*m) * n ^ (-A) / 2 = c*m*n ^ (-A) by ring, Real.exp_neg, one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (h4.trans he)
  have hQ := ThClassFb.quad_numeric q hC.le (by positivity : 0 ≤ 2 * (c*m))
    (by positivity : 0 ≤ s+1) (by positivity) hD he'
  rw [show 2 * (c*m) * D / 2 = c*m*D by ring,
    show 2 * (c*m) * n ^ (-A) / 2 = c*m*n ^ (-A) by ring] at hQ
  refine hQ.trans ?_
  rw [← Real.rpow_mul hn.le, neg_mul_neg, Real.exp_neg, Real.rpow_neg hn.le L]
  have hh := hpow.trans he
  rw [Real.rpow_add hn] at hh
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem cube_error (hq : 2 * q ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (hq0 : 0 < q) (hβ : 0 < β) (hl : 0 < lam) (hA : A < β)
    (hG : IsGridFamily q β η lam nG m sd) {K : Set (Pos d)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ x' ∈ K, (∀ l, δ ≤ planeRadius q hq l x) →
      (∀ l, δ ≤ planeRadius q hq l x') → (nG N : ℝ) ^ (-A) < gridDist q hq x x' →
      ∀ j, (∀ l, sd N j l = m N) →
      ‖(Fintype.card (GridIdx (sd N j)) : ℝ)⁻¹ • ∑ α : GridIdx (sd N j),
        rieszForce s (x - planeRotation q hq (gridAngle α) x') - angAvgForce s q hq x x'‖ ≤
        (nG N : ℝ) ^ (-L) := by
  obtain ⟨C,c,hC,hc,h⟩ := ThClassCube.tc17b_cube d q s hq hs0 hs hp hq0 K hK δ hδ
  have hn := ThClassFbGrowth.tendsto_nG hG hβ hl
  filter_upwards [hn.eventually (cube_numeric q hC hc hA hs0 L), ThClassFbGrowth.side_bounds_ev hG,
    hn.eventually (eventually_gt_atTop 0)] with N hN hm hn'
  change 0 < (nG N : ℝ) at hn'
  intro x hx x' hx' hr hr' hD j hj
  rw [show sd N j = (fun _ => m N) from funext hj, ThClassAliasOp.card_gridIdx]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hm' : 0 < (m N : ℝ) := lt_of_lt_of_le (by positivity) hm.1
  exact (h x hx x' hx' hr hr' (lt_trans (by positivity) hD) (m N)
    (by exact_mod_cast hm')).trans (hN (m N) _ hm.1 hD.le)

end KineticRiesz.Pro.Class
