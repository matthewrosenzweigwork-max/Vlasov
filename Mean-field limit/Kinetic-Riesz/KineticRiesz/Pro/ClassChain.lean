module
public import KineticRiesz.Pro.ClassCorrectIdentity
public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Pro.ClassExitDensity

/-! Relative derivatives of moving characteristics. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Asymptotics
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

section Moving
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ}

theorem moving_increment (ht : t ∈ Icc (0:ℝ) T)
    {F B : ℝ → ℝ → E}
    (hF : ∀ r ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      HasDerivWithinAt (F r) (B r u) (Icc (0:ℝ) T) u)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[Icc (0:ℝ) T] t, ∀ u ∈ uIcc t r, ‖B r u‖ ≤ ε) :
    HasDerivWithinAt (fun r => F r r - F r t) 0 (Icc (0:ℝ) T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [hB ε hε, self_mem_nhdsWithin] with r hr hr'
  simp only [sub_self, smul_zero, sub_zero]
  have hsub := uIcc_subset_Icc ht hr'
  exact (convex_Icc (min t r) (max t r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hF r hr' u (hsub hu)).mono hsub) hr left_mem_uIcc right_mem_uIcc

theorem moving_zero (ht : t ∈ Icc (0:ℝ) T)
    {F B : ℝ → ℝ → E}
    (hF : ∀ r ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      HasDerivWithinAt (F r) (B r u) (Icc (0:ℝ) T) u)
    (hB : ContinuousWithinAt (Function.uncurry B) (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) (t,t))
    (h0 : B t t = 0) :
    HasDerivWithinAt (fun r => F r r - F r t) 0 (Icc (0:ℝ) T) t := by
  refine moving_increment ht hF fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp hB ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ),self_mem_nhdsWithin] with r hr hr'
  intro u hu
  have hud : dist u t ≤ dist r t := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t r with h|h
    · rw [uIcc_of_le h] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hu.2]
    · rw [uIcc_of_ge h] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hu.1]
  have hd : dist (r,u) (t,t) < δ := by rw [Prod.dist_eq,max_eq_left hud]; exact hr
  have hh := hb (x := (r,u)) ⟨hr',uIcc_subset_Icc ht hr' hu⟩ hd
  simpa only [Function.uncurry_apply_pair,h0,dist_zero_right] using hh.le
end Moving

variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

def refAcc (s : ℝ) (hq : 2*q ≤ d) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i : Fin n) (u : ℝ) (x : Pos d) :=
  ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x

theorem flow_dist_bound (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ t ∈ Icc (0:ℝ) Tst, ∀ u ∈ Icc (0:ℝ) Tst,
      ∀ x y, ‖Ψ i t u x - Ψ i t u y‖ ≤ K * ‖x-y‖ := by
  obtain ⟨K,_,hK⟩ := Impl.LaneA.LemEstFlowC1.compFlow_C1 hd hs hsd
    (LaneA.bumpWith_nonneg hb) hζ hΨ
  refine ⟨max K 0, le_max_right _ _, fun i t ht u hu x y => ?_⟩
  obtain ⟨hc,hd,-⟩ := hK i t ht u hu
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc.differentiable (by simp) z) (fun z _ => (hd z).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

theorem pulled_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    (hTT : T ≤ Tst) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Phase d} {a : Pos d}
    (hY : HasDerivWithinAt Y ((Y t).2,a) (Icc (0:ℝ) T) t) :
    HasDerivWithinAt (fun r => Ψ i r t (Y r))
      (0,a - refAcc s hq f₀ ζ N side Ψ i t (Y t).1) (Icc (0:ℝ) T) t := by
  obtain ⟨K,hK,hL⟩ := flow_dist_bound hd hs hsd hb hζ hΨ
  obtain ⟨L,_,hF⟩ := Impl.LaneA.LemEstForce.compForce_bound_lipschitz hd hs hsd hζ hΨ
  let V := fun u (z : Phase d) => (z.2,refAcc s hq f₀ ζ N side Ψ i u z.1)
  have hV (u : ℝ) (hu : u ∈ Icc 0 Tst) (x y : Phase d) :
      ‖V u x - V u y‖ ≤ max 1 (L:ℝ) * ‖x-y‖ := by
    refine norm_prod_le_iff.2 ⟨?_,?_⟩
    · exact (norm_snd_le (x-y)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · exact ((hF i u hu).1.norm_sub_le x.1 y.1).trans
        (mul_le_mul (le_max_right _ _) (norm_fst_le (x-y)) (norm_nonneg _) (by positivity))
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 Tst := Icc_subset_Icc_right hTT
  have ht' := hsub ht
  let G := fun r u => Ψ i r u (Y r)
  have hG (r) (hr : r ∈ Icc (0:ℝ) T) (u) (hu : u ∈ Icc (0:ℝ) T) :
      HasDerivWithinAt (G r) (V u (G r u)) (Icc (0:ℝ) T) u :=
    (hΨ.flow_ode i (Y r) r (hsub hr) u (hsub hu)).mono hsub
  have hid (r) (hr : r ∈ Icc (0:ℝ) T) : G r r = Y r := congrFun (hΨ.flow_id i r (hsub hr)) _
  let D := fun r u => G r u - G t u
  let A := fun r u => V u (G r u) - V u (G t u)
  have hi : HasDerivWithinAt (fun r => D r r - D r t) 0 (Icc (0:ℝ) T) t := by
    refine moving_increment ht (B := A) (fun r hr u hu => (hG r hr u hu).sub (hG t ht u hu))
      fun ε hε => ?_
    have hh := ((hY.continuousWithinAt.sub (hG t ht t ht).continuousWithinAt).norm).const_mul
      (max 1 (L:ℝ) * K)
    have hel : max 1 (L:ℝ) * K * ‖Y t - G t t‖ < ε := by simp [hid t ht,hε]
    filter_upwards [hh.eventually (gt_mem_nhds hel), self_mem_nhdsWithin] with r hr hr'
    intro u hu
    have hu' := hsub (uIcc_subset_Icc ht hr' hu)
    refine (hV u hu' _ _).trans ?_
    have hl := hL i r (hsub hr') u hu' (Y r) (G t r)
    have he : Ψ i r u (G t r) = G t u := congrFun (hΨ.flow_comp i t ht' r (hsub hr') u hu') _
    rw [he] at hl
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ max 1 (L:ℝ))).trans ?_
    rw [← mul_assoc]
    exact le_of_lt hr
  have hder := (((hY.sub (hG t ht t ht)).sub hi).add_const (G t t))
  have heq (r) (hr : r ∈ Icc (0:ℝ) T) : Ψ i r t (Y r) = Y r - G t r - (D r r - D r t) + G t t := by
    change G r t = _
    unfold D
    rw [hid r hr]
    abel
  have hval : ((Y t).2,a) - V t (G t t) - (0:Phase d) =
      (0,a-refAcc s hq f₀ ζ N side Ψ i t (Y t).1) := by
    rw [hid t ht, sub_zero]
    simp [V]
  rw [← hval]
  exact hder.congr heq (heq t ht)

#print axioms pulled_deriv
