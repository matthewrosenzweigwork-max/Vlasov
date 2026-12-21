module
public import KineticRiesz.Pro.MainCBTime
public import KineticRiesz.Pro.MainCPairTransport
public import KineticRiesz.Pro.MainCGLip

/-! The primitive has a Lipschitz time bound independent of the
terminal velocity when evaluated along Vlasov trajectories. This
permits a bounded difference quotient in the projections. -/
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

open KineticRiesz.Impl.LaneC.PairFlow

theorem join_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {v w : E} {t : ℝ} {S : Set ℝ}
    (h : HasDerivWithinAt g v S t) (h' : HasDerivWithinAt g' w S t) {W : Set ℝ} (hW : W ⊆ S) :
    HasDerivWithinAt (fun u => (g u,g' u)) (v,w) W t := (h.prodMk h').mono hW

theorem pairB_characteristic_le (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hF : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R))
    (hG : Continuous (fun z : ℝ × Phase d × Phase d =>
      pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 z.1)) (a z.1) z.2.1 z.2.2))
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    (hGL : ∀ u ∈ Icc (0:ℝ) T,
      (∀ z y, |pairG K χ ψ r b lam c (f u) (a u) z y| ≤ M) ∧
      LipschitzWith LG (fun z : Phase d × Phase d =>
        pairG K χ ψ r b lam c (f u) (a u) z.1 z.2))
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R (max (t-2*h) 0) t P)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {E : ℝ} (hE : 0 ≤ E) (he : ∀ y, ‖((N:ℝ)-1)⁻¹ • KR K χ R y‖ ≤ E)
    {v : ℝ} (hv : v ∈ Icc 0 t) (x y : Phase d) :
    |B K χ ψ f a r b lam h c Q (v, Φ v x, Φ v y) -
     B K χ ψ f a r b lam h c Q (t, Φ t x, Φ t y)| ≤
      (2 * (M:ℝ) + pairLip L LR LG h * (E * Real.exp (max 1 (L:ℝ) * T))) * (t-v) := by
  let z := (Φ t x, Φ t y)
  have hsub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have ht' : t ∈ Icc (max (t-h) 0) t := ⟨max_le (by linarith) ht.1, le_rfl⟩
  have hv' : v ∈ Icc (0:ℝ) T := ⟨hv.1, hv.2.trans ht.2⟩
  have hG0 := fun u hu => (hGL u hu).1
  have hlip := pairLip_nonneg L LR LG hh
  rcases le_total h (t-v) with hhv|hhv
  · refine (abs_sub _ _).trans ((add_le_add (pairBA_bound hh hv' hG0 Q (Φ v x, Φ v y)).1
      (pairBA_bound hh ht hG0 Q z).1).trans ?_)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) hhv hh.le (by positivity)
  have hv'' : v ∈ Icc (max (t-h) 0) t := ⟨max_le (by linarith) hv.1,hv.2⟩
  have hD := pairB_during hN hh ht hF hKR hG hQ hP z
  have hd (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t) :
      ‖pairG K χ ψ r b lam c (f u) (a u) (P z u).1 (P z u).2 -
        A K χ ψ f a r b lam h c Q (u,P z u)‖ ≤ 2 * (M:ℝ) := by
    rw [Real.norm_eq_abs, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hG0 u (hsub hu) _ _)
      (pairBA_bound hh (hsub hu) hG0 Q (P z u)).2)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hd
    (convex_Icc _ _) ht' hv''
  rw [(hP z).1,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm v,
    abs_of_nonneg (sub_nonneg.mpr hv.2)] at hm
  have hsub' : Icc (max (t-2*h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  let Y := fun u => (Φ u x, Φ u y)
  have hY (u : ℝ) (hu : u ∈ Icc (max (t-2*h) 0) t) :=
    join_deriv (hsol.flow_ode x u (hsub' hu)) (hsol.flow_ode y u (hsub' hu)) hsub'
  have hdisp := pair_displacement (fun u => vlasovForce K (f u))
    (fun u => ((N:ℝ)-1)⁻¹ • KR K χ R ((P z u).1.1 - (P z u).2.1))
    (fun u => ((N:ℝ)-1)⁻¹ • KR K χ R ((P z u).2.1 - (P z u).1.1))
    (fun u hu => hF u (hsub' (Ioc_subset_Icc_self hu))) (hP z).2 (fun _ _ => ⟨he _, he _⟩)
    hY (hP z).1 hE v ⟨max_le (by linarith) hv.1, hv.2⟩
  have hspace := pairB_phase_lip hN hh hv' hF hKR hG hQ hGL (Y v) (P z v)
  rw [norm_sub_rev (Y v), ← dist_eq_norm] at hspace
  have hd' : dist (P z v) (Y v) ≤ E * Real.exp (max 1 (L:ℝ) * T) * (t-v) := by
    rw [mul_right_comm]
    refine hdisp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hE (sub_nonneg.mpr hv.2)))
    exact mul_le_mul_of_nonneg_left (by linarith [hv.1,ht.2]) (by positivity)
  rw [add_mul, add_comm, mul_assoc (pairLip _ _ _ _)]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (hspace.trans (mul_le_mul_of_nonneg_left hd' hlip)) hm)

#print axioms pairB_characteristic_le
end KineticRiesz.Pro.MainC
