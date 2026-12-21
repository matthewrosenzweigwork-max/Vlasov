module
public import KineticRiesz.Pro.MainCAlong
public import KineticRiesz.Impl.LaneC.LemPairDeriv

/-! Bounds and spatial Lipschitz estimates for the raw pair primitive and
uniform bound for the time average, on every short window. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

theorem triangular_weight_bound (hh : 0 < h)
    {u : ℝ} (hu : u ∈ Icc (max (t - h) 0) t) : |1 - (t-u)/h| ≤ 1 := by
  have hwu : 0 ≤ 1 - (t-u)/h := by
    rw [sub_nonneg, div_le_one hh]
    linarith [(le_max_left _ _).trans hu.1]
  rw [abs_of_nonneg hwu]
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hu.2) hh.le)

theorem pairBA_bound (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hG : ∀ u ∈ Icc (0:ℝ) T, ∀ z y, |pairG K χ ψ r b lam c (f u) (a u) z y| ≤ M)
    (Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d) (z : Phase d × Phase d) :
    |B K χ ψ f a r b lam h c Q (t,z)| ≤ M * h ∧ |A K χ ψ f a r b lam h c Q (t,z)| ≤ M := by
  have hut : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hu (u) (hu : u ∈ uIoc (max (t-h) 0) t) : u ∈ Icc (max (t-h) 0) t := by
    rw [uIoc_of_le hut] at hu
    exact Ioc_subset_Icc_self hu
  have hb (u) (hu' : u ∈ uIoc (max (t-h) 0) t) := hG u
    (Icc_subset_Icc (le_max_right _ _) ht.2 (hu u hu')) (Q t z u).1 (Q t z u).2
  have hb' : (M:ℝ) * |t - max (t-h) 0| ≤ M * h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    exact mul_le_mul_of_nonneg_left hth M.2
  constructor
  · rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (M:ℝ)) ?_).trans hb'
    intro u hu'
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (triangular_weight_bound hh (hu u hu'))).trans (hb u hu')
  · unfold A pairA
    rw [abs_mul, abs_of_pos (inv_pos.mpr hh), ← Real.norm_eq_abs, inv_mul_le_iff₀ hh, mul_comm h]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (M:ℝ)) ?_).trans hb'
    exact fun u hu' => by rw [Real.norm_eq_abs]; exact hb u hu'

noncomputable def pairLip (L LR LG : ℝ≥0) (h : ℝ) : ℝ :=
  LG * Real.exp (max 1 ((L:ℝ) + 2 * LR) * h) * h

theorem pairB_phase_lip (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hF : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R))
    (hG : Continuous (fun z : ℝ × Phase d × Phase d =>
      pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 z.1)) (a z.1) z.2.1 z.2.2))
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    (hGL : ∀ u ∈ Icc (0:ℝ) T,
      (∀ z y, |pairG K χ ψ r b lam c (f u) (a u) z y| ≤ M) ∧
      LipschitzWith LG (fun z : Phase d × Phase d =>
        pairG K χ ψ r b lam c (f u) (a u) z.1 z.2)) (z y : Phase d × Phase d) :
    |B K χ ψ f a r b lam h c Q (t,z) - B K χ ψ f a r b lam h c Q (t,y)| ≤
      pairLip L LR LG h * ‖z-y‖ := by
  have hut : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have sub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hF' : ∀ u ∈ Icc (max (t-h) 0) t, LipschitzWith L (vlasovForce K (f u)) :=
    fun u hu => hF u (sub hu)
  have hG' := fun u hu => (hGL u (sub hu)).1
  have hi := pairB_integrand_intervalIntegrable (hQ t ht) hF' hKR hN hut hh hth hG'
    _ hG.measurable (fun u hu z y => by
      have e : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 (sub hu))
      simp only [e])
  let lp := Real.exp (max 1 ((L:ℝ) + 2 * LR) * h)
  have hlp : 0 < lp := Real.exp_pos _
  simp only [B,pairB]
  rw [← intervalIntegral.integral_sub (hi z) (hi y), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (LG:ℝ)*lp*‖z-y‖) ?_).trans ?_
  · intro u hu
    rw [uIoc_of_le hut] at hu
    have hu' := Ioc_subset_Icc_self hu
    have hp := pairPath_lip (fun v hv => hF' v (Ioc_subset_Icc_self hv)) hKR hN (hQ t ht) hu'
    have hpath : dist (Q t z u) (Q t y u) ≤ lp * ‖z-y‖ := by
      refine (hp.dist_le_mul z y).trans ?_
      rw [dist_eq_norm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hth (by positivity)
    have hglu := (hGL u (sub hu')).2.dist_le_mul (Q t z u) (Q t y u)
    rw [Real.dist_eq] at hglu
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (triangular_weight_bound hh hu')).trans
      (hglu.trans (mul_le_mul_of_nonneg_left hpath LG.2))
  · rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    exact (mul_le_mul_of_nonneg_left hth (by positivity)).trans_eq (by unfold pairLip lp; ring)

#print axioms pairBA_bound
#print axioms pairB_phase_lip
end KineticRiesz.Pro.MainC
