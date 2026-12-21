module
public import KineticRiesz.Ext.KRLaw.Spread
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}

open KRCycles Recovery
variable {lam a b c u V W η R r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → Tuple d n → Config d (2*n)}
    {σ : ℕ → ℝ}
    {Q Q' : Tuple d n} {o : Bool}


theorem residual_eq {Y : Tuple d n → Config d (2*n)} {h : ℝ} (hh : 0 < h)
    (i : Fin n) (a : Fin 2) (hq : |(Q i).2.2| ≤ 1/4) :
    (Y Q (finProdFinEquiv (a,i))).1 - broken h (Q i) a (side o*h) =
      residual h o Y Q i a - (side o*h-h*(Q i).2.2) • speed o a (Q i).2 := by
  rw [broken_eq hh _ _ _ hq,vel_eq,smul_add,residual]
  abel

theorem residual_sub {Y : Tuple d n → Config d (2*n)} {h T : ℝ} (hh : 0 < h)
    (i : Fin n) (a : Fin 2) (hq : |(Q i).2.2| ≤ 1/4) (hq' : |(Q' i).2.2| ≤ 1/4)
    (hi : (Q i).2 = (Q' i).2)
    (ht : dist (piece o h (Q i) a (Y Q (finProdFinEquiv (a,i))))
      (piece o h (Q' i) a (Y Q' (finProdFinEquiv (a,i)))) ≤ T) :
    ‖residual h o Y Q i a - residual h o Y Q' i a‖ ≤ h*T ∧
      ‖((Y Q (finProdFinEquiv (a,i))).2 - (Q i).1.2) -
         ((Y Q' (finProdFinEquiv (a,i))).2 - (Q' i).1.2)‖ ≤ T := by
  have he := dev_diff_le hh _ _ _ _ _ _ ht
  rw [residual_eq hh i a hq,residual_eq hh i a hq',vel_eq,vel_eq,
    hi,sub_sub_sub_cancel_right,← sub_sub,← sub_sub,sub_sub_sub_cancel_right] at he
  exact he

theorem precise_section {Z : Tuple d n → Config d (2*n)}
    {A : Set (Tuple d n)} {ε σ₀ τ : ℝ}
    (hs : 0 < s ∧ s < d) (hl : 0 < lam) (hm : Measurable Z)
    (ha : ∀ q ∈ A, ∀ i, |(q i).2.2| ≤ 1/4)
    (hh : 0 < stepH a (2*n)) (hε : stepH a (2*n)*σ₀ + 2*stepH a (2*n)*W < ε)
    (hσ : σ₀ < ε) (hτ : 0 < τ)
    (hp : Precise s lam a W σ₀ τ o Z A) :
    SectionEst (stepH a (2*n)) ε τ o (rawAt s lam a o Z) A := by
  refine ⟨rawAt_meas hs hl _ _ hm,ha,?_,?_⟩
  · intro q hq i k
    have hsize := hp.size q hq i
    rw [dev_pair s lam hh _ _ _ i (ha q hq i),Prod.norm_def,max_le_iff] at hsize
    have hsize' : ‖piece o (stepH a (2*n)) (q i) k
        (rawAt s lam a o Z q (finProdFinEquiv (k,i)))‖ ≤ σ₀ := by
      fin_cases k
      · exact hsize.1
      exact hsize.2
    obtain ⟨h1,h2⟩ := dev_le hh _ _ _ _ hsize'
    constructor
    · have hle := add_le_add h1 (broken_center hh _ _ k (ha q hq i) (hp.box q hq i))
      rw [← dist_eq_norm,← dist_eq_norm] at hle
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt ((dist_triangle _ _ _).trans hle) hε
    rw [vel_eq,add_comm,← sub_sub] at h2
    exact h2.trans_lt hσ


  intro q hq q' hq' D hD he hc hv i k
  obtain ⟨heq,hb⟩ := spread_center hh hD o he hc hv
  have hvar := (hp.diff q hq q' hq' heq i).trans (mul_le_mul_of_nonneg_left hb hτ.le)
  rw [dev_pair s lam hh _ _ _ i (ha q hq i),dev_pair s lam hh _ _ _ i (ha q' hq' i),
    Prod.dist_eq,max_le_iff] at hvar
  rw [mul_assoc]
  refine residual_sub hh i k (ha q hq i) (ha q' hq' i) (he i) ?_
  fin_cases k
  · exact hvar.1
  exact hvar.2

end KineticRiesz.Pro.Round
