module

public import KineticRiesz.Impl.LaneA.ThClassStabAsym
public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.Shared.Phase

/-!
# th:class TC-19 layer 6c-4 (author A): the numeric choices of PRD-58 and continuity of `Λ`

`tc19_numerics_ev`: eventually in real `n`, with `ε = n^{-γ}`, `C₀ = C + 2` (P58-2), `𝒜(0)`-bound `3n^{1+R}e^{-n^θ}`,
`η = e^{-c n^{β-A'}}`, rate integral `∫Λ ≤ n^{2R}` and barrier `M = ε n^{-A-2}` (P58-2): `B < M`, `B ≤ e^{-n^θ/2}`,
`4e^{-n^θ/2} ≤ n^{-A}`, `C₀ ε T ≤ 1`, `C_d n^{-A-2} ≤ δ/π`. `continuousOn_Lam`: `Λ` of l.4580 is continuous on `[0,T]`
when `Ξ` is and the pair distances stay above a positive level.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Real

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem tc19_numerics_ev {R θ β A A' cf T Cf Cd δ γ : ℝ} (hR : 0 < R) (hRθ : R < θ) (hθ : θ < β - A')
    (hcf : 0 < cf) (hT : 0 < T) (hCf : 0 ≤ Cf) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hA2 : 0 < A + 2) (hδ : 0 < δ)
    (hCd : 0 ≤ Cd) :
    ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ n ^ (-γ) ≤ 1 ∧ (Cf + 2) * n ^ (-γ) * T ≤ 1 ∧
      (3 * n ^ (1 + R) * exp (-(n ^ θ)) + exp (-(cf * n ^ (β - A'))) * T) *
          exp (T * (n ^ R + (Cf + 2) * n ^ (-γ)) + Cf * (n ^ R)⁻¹ * n ^ (2 * R)) < n ^ (-γ) * n ^ (-A - 2) ∧
      (3 * n ^ (1 + R) * exp (-(n ^ θ)) + exp (-(cf * n ^ (β - A'))) * T) *
          exp (T * (n ^ R + (Cf + 2) * n ^ (-γ)) + Cf * (n ^ R)⁻¹ * n ^ (2 * R)) ≤ exp (-(n ^ θ) / 2) ∧
      4 * exp (-(n ^ θ) / 2) ≤ n ^ (-A) ∧ Cd * n ^ (-A - 2) ≤ δ / π := by
  have hθ0 : 0 < θ := hR.trans hRθ
  have hC₀T : 0 < (Cf + 2) * T := by positivity
  have hK : 0 < δ / (π * (Cd + 1)) := by have := pi_pos; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), rpow_neg_le_ev hγ0 (one_div_pos.2 hC₀T),
    stab_bound_ev (C₀ := Cf + 2) hR hRθ hθ hcf hT hCf, four_exp_le_ev (A := A) hθ0, rpow_neg_le_ev hA2 hK]
    with n hn1 hnγ hstab h4 hnA
  have hn0 : 0 < n := by linarith
  have hγle : n ^ (-γ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hγpos : 0 < n ^ (-γ) := rpow_pos_of_pos hn0 _
  have hX : 0 < n ^ R := rpow_pos_of_pos hn0 _
  refine ⟨hn1, hγle, ?_, ?_, ?_, h4, ?_⟩
  · rw [le_div_iff₀ hC₀T] at hnγ
    · nlinarith
  -- the main bound
  · have h2R : n ^ (2 * R) = n ^ R * n ^ R := by rw [show 2 * R = R + R by ring, rpow_add hn0]
    have hexp : T * (n ^ R + (Cf + 2) * n ^ (-γ)) + Cf * (n ^ R)⁻¹ * n ^ (2 * R) ≤
        (T + Cf) * n ^ R + T * (Cf + 2) := by
      rw [h2R]
      have e : Cf * (n ^ R)⁻¹ * (n ^ R * n ^ R) = Cf * n ^ R := by field_simp
      rw [e]
      have : T * ((Cf + 2) * n ^ (-γ)) ≤ T * (Cf + 2) := by
        have := mul_le_mul_of_nonneg_left hγle (show 0 ≤ Cf + 2 by linarith)
        nlinarith
      nlinarith
    have hP : 0 ≤ 3 * n ^ (1 + R) * exp (-(n ^ θ)) + exp (-(cf * n ^ (β - A'))) * T := by positivity
    have h1 : (3 * n ^ (1 + R) * exp (-(n ^ θ)) + exp (-(cf * n ^ (β - A'))) * T) *
        exp (T * (n ^ R + (Cf + 2) * n ^ (-γ)) + Cf * (n ^ R)⁻¹ * n ^ (2 * R)) ≤
        exp (-(n ^ θ) / 2) * n ^ (-A - 3) := by
      refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) hP) ?_
      refine le_trans (le_of_eq ?_) hstab
      ring
    have h3 : n ^ (-A - 3) = n ^ (-A - 2) * n ^ (-1 : ℝ) := by
      rw [← rpow_add hn0]; ring_nf
    have h5 : n ^ (-1 : ℝ) ≤ n ^ (-γ) := rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h6 : exp (-(n ^ θ) / 2) < 1 := by
      have := rpow_pos_of_pos hn0 θ
      calc exp (-(n ^ θ) / 2) < exp 0 := exp_lt_exp.2 (by linarith)
        _ = 1 := exp_zero
    have h7 : 0 < n ^ (-A - 2) * n ^ (-1 : ℝ) := by positivity
    calc _ ≤ exp (-(n ^ θ) / 2) * n ^ (-A - 3) := h1
      _ = exp (-(n ^ θ) / 2) * (n ^ (-A - 2) * n ^ (-1 : ℝ)) := by rw [h3]
      _ < 1 * (n ^ (-A - 2) * n ^ (-1 : ℝ)) := mul_lt_mul_of_pos_right h6 h7
      _ ≤ n ^ (-γ) * n ^ (-A - 2) := by
        rw [one_mul, mul_comm (n ^ (-γ))]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
  · have h2R : n ^ (2 * R) = n ^ R * n ^ R := by rw [show 2 * R = R + R by ring, rpow_add hn0]
    have hexp : T * (n ^ R + (Cf + 2) * n ^ (-γ)) + Cf * (n ^ R)⁻¹ * n ^ (2 * R) ≤
        (T + Cf) * n ^ R + T * (Cf + 2) := by
      rw [h2R]
      have e : Cf * (n ^ R)⁻¹ * (n ^ R * n ^ R) = Cf * n ^ R := by field_simp
      rw [e]
      have : T * ((Cf + 2) * n ^ (-γ)) ≤ T * (Cf + 2) := by
        have := mul_le_mul_of_nonneg_left hγle (show 0 ≤ Cf + 2 by linarith)
        nlinarith
      nlinarith
    have hP : 0 ≤ 3 * n ^ (1 + R) * exp (-(n ^ θ)) + exp (-(cf * n ^ (β - A'))) * T := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) hP) ?_
    refine le_trans (le_of_eq ?_) (hstab.trans ?_)
    · ring
    · have : n ^ (-A - 3) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have := exp_pos (-(n ^ θ) / 2)
      nlinarith
  · rw [show -(A + 2) = -A - 2 by ring] at hnA
    have hc := mul_le_mul_of_nonneg_left hnA hCd
    have hpi := pi_pos
    have e : Cd * (δ / (π * (Cd + 1))) ≤ δ / π := by
      have hC1 : Cd + 1 ≠ 0 := (show (0 : ℝ) < Cd + 1 by linarith).ne'
      have e1 : Cd * (δ / (π * (Cd + 1))) = δ / π * (Cd / (Cd + 1)) := by
        field_simp
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith))
    linarith

theorem continuousOn_Lam {d q : ℕ} (hq : 2 * q ≤ d) {ng : ℕ} (Ξ : ℝ → Fin ng → Phase d) {T n a nA : ℝ}
    (hΞc : ∀ i, ContinuousOn (fun t => Ξ t i) (Icc 0 T)) (hnA : 0 < nA)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → nA < gridDist q hq (Ξ t i).1 (Ξ t j).1) :
    ContinuousOn (fun t => 1 + ⨆ i, n⁻¹ * ∑ j ∈ Finset.univ.erase i,
      gridDist q hq (Ξ t i).1 (Ξ t j).1 ^ (-a - 1)) (Icc 0 T) := by
  have hfst : ∀ i, ContinuousOn (fun t => (Ξ t i).1) (Icc 0 T) := fun i =>
    continuous_fst.comp_continuousOn (hΞc i)
  have hg : ∀ i j, ContinuousOn (fun t => gridDist q hq (Ξ t i).1 (Ξ t j).1) (Icc 0 T) := by
    intro i j
    have hp : ContinuousOn (fun t => ((Ξ t i).1, (Ξ t j).1)) (Icc 0 T) := (hfst i).prodMk (hfst j)
    exact ((continuous_gridDist q hq).comp_continuousOn hp).congr fun t _ => by
      simp only [Function.comp_apply]
  have hterm : ∀ i, ContinuousOn (fun t => n⁻¹ * ∑ j ∈ Finset.univ.erase i,
      gridDist q hq (Ξ t i).1 (Ξ t j).1 ^ (-a - 1)) (Icc 0 T) := by
    intro i
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj => ?_)
    exact (hg i j).rpow_const fun t ht =>
      Or.inl (ne_of_gt (hnA.trans (hsep t ht i j (Finset.ne_of_mem_erase hj).symm)))
  refine continuousOn_const.add ?_
  rcases isEmpty_or_nonempty (Fin ng) with hE | hE
  · simp only [Real.iSup_of_isEmpty]
    exact continuousOn_const
  · exact (ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ => hterm i).congr
      fun t _ => (Finset.sup'_univ_eq_ciSup _).symm

theorem Lam_nonneg {d q : ℕ} (hq : 2 * q ≤ d) {ng : ℕ} (X : Fin ng → Phase d) {n a nA : ℝ} (hn : 0 ≤ n)
    (hnA : 0 < nA) (hsep : ∀ i j, i ≠ j → nA < gridDist q hq (X i).1 (X j).1) :
    0 ≤ 1 + ⨆ i, n⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (X i).1 (X j).1 ^ (-a - 1) := by
  have : 0 ≤ ⨆ i, n⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (X i).1 (X j).1 ^ (-a - 1) :=
    Real.iSup_nonneg fun i => mul_nonneg (inv_nonneg.2 hn) (Finset.sum_nonneg fun j hj =>
      rpow_nonneg (hnA.trans (hsep i j (Finset.ne_of_mem_erase hj).symm)).le _)
  linarith

end KineticRiesz.Impl.LaneA.ThClassStab
