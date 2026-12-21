module
public import KineticRiesz.Pro.ClassQRate
public import KineticRiesz.Pro.ClassQRateBudget
/-! The polynomial bound for a finite retained correction. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneT.LemEst

theorem pair_sup (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) {χ φ : ℝ → ℝ} {b C H M D t : ℝ} {i j : Fin n}
    (ht : t ∈ Icc (0:ℝ) Tst) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) (hb : 0 < b) (hb1 : b ≤ 1)
    (hpt : PointBounds s hq f₀ h χ H φ N side Ψ b i j t C M)
    (hD : 3 ≤ D) (hD' : C * (2*H)^2 * (1+M) ≤ D)
    {z y : Phase d} (hz : 0 < compDens f₀ Ψ i t z) (hy : 0 < compDens f₀ Ψ j t y) :
    |pairKernel s hq f₀ h χ H φ N side Ψ b i j t z y| ≤
      D * (1 + Real.log n)^D * b ^ (-(((d-q : ℕ) : ℝ)/2+orbitExcess d q s)) := by
  let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
  have hL := Real.log_natCast_nonneg n
  have hpow : (Real.log n)^2 ≤ (1 + Real.log n)^3 :=
    (show (Real.log n)^2 ≤ (1 + Real.log n)^2 by gcongr; linarith).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  let u := (0:ℝ)
  have hprofile : profile hq Ψ i j M b t u z y ≤ 1 + M := by
    refine (profile_bounds hq Ψ i j hM hb t u z y).2.trans (by
      gcongr
      exact mul_le_of_le_one_right hM (Real.rpow_le_one hb.le hb1 (by positivity)))
  have hh := (hpt 0 le_rfl (Real.sqrt_nonneg b) z y hz hy).1.2
  rw [transKernel,add_zero,hΨ.flow_id i _ ht,hΨ.flow_id j _ ht] at hh
  refine hh.trans ?_
  calc
    _ ≤ C * (2 * (H * Real.log n))^2 * b^(-a) * (1+M) :=
      mul_le_mul_of_nonneg_left hprofile (by positivity)
    _ = C * (2*H)^2 * (1+M) * (Real.log n)^2 * b^(-a) := by ring
    _ ≤ C * (2*H)^2 * (1+M) * (1 + Real.log n)^3 * b^(-a) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (logAbsorb hD hD' hL) (by positivity)



theorem q_deriv_bound (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hJ : JointData s hq f₀ h χ N side Ψ Tst)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (S : Finset ℕ) (B : ℕ → ℝ) (hS : ∀ k ∈ S, 0 < B k ∧ B k ≤ 1/2 ∧ T + Real.sqrt (B k) ≤ Tst)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hpos : ∀ i, 0 < compDens f₀ Ψ i t (Y t i))
    {e u : ℝ} (hn : 3 ≤ (n:ℝ)) (hu : 0 ≤ u)
    (hD : ∀ i, ‖a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1‖ ≤ (n:ℝ)^u)
    (c : ℕ → ℝ) (hc : ∑ k ∈ S, c k ≤ (n:ℝ)^e)
    (hV : ∀ k ∈ S, ∀ i j, i ≠ j →
      |avgV s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j)| ≤ c k)
    (hP : ∀ k ∈ S, ∀ i j, i ≠ j →
      |pairKernel s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j)| ≤ c k)
    (hL : ∀ k ∈ S, ∀ i j, i ≠ j →
      ‖gradL s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j)‖ ≤ c k) :
    ∃ v, HasDerivWithinAt (fun r => statSum S (fun k i j => avgU s hq f₀ h χ H φ N side Ψ (B k) i j r) (Y r))
      v (Icc (0:ℝ) T) t ∧ |v| ≤ (n:ℝ)^(2+e+u) := by
  refine ⟨_, q_deriv hd hs hsd hb hζ hΨ hJ hχ hχ0 hH hφ hsupp S B hS ht hY hpos,
    qRate_bound hn hu ?_ ?_ ?_ hD⟩
  · intro i j hij
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk => hV k hk i j hij).trans hc)
  · intro i j hij
    have hh := (Finset.abs_sum_le_sum_abs (fun k => pairKernel s hq f₀ h χ H φ N side Ψ (B k)
        i j t (Y t i) (Y t j)) S).trans ((Finset.sum_le_sum fun k hk => hP k hk i j hij).trans hc)
    simpa only [pairKernel, cutScore_apply, pairAct, scoreCLM, map_sum, Finset.sum_add_distrib] using hh
  · intro i j hij
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => hL k hk i j hij).trans hc)

#print axioms q_deriv_bound
