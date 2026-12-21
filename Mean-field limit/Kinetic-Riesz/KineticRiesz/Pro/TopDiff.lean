module

public import KineticRiesz.Impl.LaneO.Packet.CarrierChain
public import KineticRiesz.Impl.LaneO.Packet.CarrierDeriv
public import KineticRiesz.Impl.LaneO.Packet.RhoCmMinus2
public import KineticRiesz.Impl.LaneSF.Packet.CoeffC2
public import KineticRiesz.Impl.LaneM.Packet.TopAffine

/-! # The differentiated density formula
The preceding density estimate uses only orders up to m−2. For higher orders
we differentiate the formula locally in y, without a uniform bound on high jets.
The resulting equality uses exactly the operators in the top-order split.
See the manuscript, lines 7381–7386 and 7428–7454. -/

set_option autoImplicit false

public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open scoped ContDiff

variable {d : ℕ}

/-- Quantitative bounds for W are only needed at low orders. Qualitative smoothness
of the very same inverse follows by uniqueness at each finite order. -/
theorem inverse_smooth {Y W : Phase d → Pos d} {τ ε : ℝ}
    (hY : ContDiff ℝ ∞ Y) (hτ : 1 / 2 ≤ τ) (hε : ε ≤ 1 / 4)
    (hB : ∀ p, ‖iteratedFDeriv ℝ 1 (fun z : Phase d => Y z - (z.1 + τ • z.2)) p‖ ≤ ε)
    (hWl : ∀ ξ w : Pos d, W (ξ, Y (ξ, w)) = w) :
    ContDiff ℝ ∞ W := by
  refine contDiff_infty.2 fun n => ?_
  have he : ContDiff ℝ ∞ (fun z : Phase d => Y z - (z.1 + τ • z.2)) :=
    hY.sub (contDiff_fst.add (contDiff_snd.const_smul τ))
  obtain ⟨W', hc, hr, -⟩ := exists_inverse_contDiff (n := n + 1) (by omega)
    hτ hε (he.of_le (by exact_mod_cast le_top)) hB
  have heq : W = W' := by
    funext q
    obtain ⟨ξ,y⟩ := q
    have hi : Y (ξ, W' (ξ, y)) = y := by simpa using hr ξ y
    exact (congrArg (fun a => W (ξ,a)) hi.symm).trans (hWl ξ _)
  rw [heq]
  exact hc.of_le (by exact_mod_cast Nat.le_succ n)

/-- Differentiation in the second factor, uniformly on a fixed compact support. -/
theorem pd_integral {H : Phase d → ℝ} {S : Set (Pos d)} (hS : IsCompact S)
    (hc : ContDiff ℝ ∞ H) (hH : ∀ ξ ∉ S, (fun z => H (ξ,z)) = (fun _ => 0))
    (i : Fin d) (y : Pos d) :
    pd i (fun z => ∫ ξ, H (ξ,z)) y = ∫ ξ, pd i (fun z => H (ξ,z)) y := by
  let D : Phase d → Pos d →L[ℝ] ℝ := fun q =>
    (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hd : Continuous D := (hc.continuous_fderiv (by simp)).clm_comp continuous_const
  have hder : ∀ ξ z, HasFDerivAt (fun t => H (ξ,t)) (D (ξ,z)) z :=
    fun ξ z => ((hc.differentiable (by simp)) (ξ,z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right ξ z)
  have hD : ∀ ξ ∉ S, ∀ z, D (ξ,z) = 0 := by
    intro ξ hξ z
    rw [← (hder ξ z).fderiv, hH ξ hξ]
    simp
  have hi : Integrable (fun ξ => D (ξ,y)) :=
    (hd.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hS fun ξ hξ =>
        Classical.byContradiction fun hn => hξ (hD ξ hn y))
  obtain ⟨B,hB⟩ := (hS.prod (isCompact_closedBall y 1)).exists_bound_of_continuousOn hd.continuousOn
  have hInt : HasFDerivAt (fun z => ∫ ξ, H (ξ,z)) (∫ ξ, D (ξ,y)) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z ξ => H (ξ,z))
      (F' := fun z ξ => D (ξ,z)) (bound := S.indicator fun _ => B)
      (ball_mem_nhds y one_pos)
      (Eventually.of_forall fun z =>
        (hc.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ?_ hi.aestronglyMeasurable ?_
      ((integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne))
      (ae_of_all _ fun ξ z _ => hder ξ z)
    · exact (hc.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hS fun ξ hξ =>
          Classical.byContradiction fun hn => hξ (congrFun (hH ξ hn) y))
    · refine ae_of_all _ fun ξ z hz => ?_
      by_cases hξ : ξ ∈ S
      · rw [indicator_of_mem hξ]
        exact hB (ξ,z) ⟨hξ, ball_subset_closedBall hz⟩
      · simp [indicator_of_notMem hξ, hD ξ hξ z]
  rw [pd, hInt.fderiv, ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact congrArg (fun T : Pos d →L[ℝ] ℝ => T (eV i)) (hder ξ y).fderiv.symm

/-- No quantitative x-derivative bound is required above the bootstrap order. -/
theorem pdList_integral {F : Phase d → ℝ} {S : Set (Pos d)} (hS : IsCompact S)
    (hF : ContDiff ℝ ∞ F) (hs : ∀ ξ : Pos d, ξ ∉ S → ∀ z, F (ξ, z) = 0)
    (il : List (Fin d)) (y : Pos d) :
    pdList il (fun z => ∫ ξ, F (ξ,z)) y = ∫ ξ, pdList il (fun z => F (ξ,z)) y := by
  have hsm : ∀ L : List (Fin d), ContDiff ℝ ∞
      (fun q : Phase d => pdList L (fun z => F (q.1,z)) q.2) := by
    intro L
    induction L with
    | nil => exact hF
    | cons i L ih =>
      let H : Phase d → ℝ := fun q => pdList L (fun z => F (q.1,z)) q.2
      have hh : ContDiff ℝ ∞ H := ih
      have he : (fun q : Phase d => pdList (i :: L) (fun z => F (q.1,z)) q.2) =
          fun q => fderiv ℝ H q ((0 : Pos d), eV i) := by
        funext q
        exact fderiv_slice (hh.differentiable (by simp)) q.1 q.2 (eV i)
      rw [he]
      exact (hh.fderiv_right le_rfl).clm_apply contDiff_const
  have hzero : ∀ L : List (Fin d), pdList L (fun _ => 0) = (fun _ => 0) := by
    intro L
    induction L with
    | nil => rfl
    | cons l L h => funext w; simp [pdList, h, pd]
  induction il generalizing y with
  | nil => rfl
  | cons i L ih =>
    rw [pdList, funext ih]
    refine pd_integral hS (hsm L) ?_ i y
    intro ξ hξ
    show pdList L (fun z => F (ξ,z)) = _
    rw [funext (hs ξ hξ), hzero]

/-- S-E2's exact density formula, differentiated at arbitrary order. -/
theorem derivative_formula {Y W : Phase d → Pos d} {G : Phase d → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hW : ContDiff ℝ ∞ W)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hr : ∀ ξ z : Pos d, Y (ξ,W (ξ,z)) = z)
    (hp : ∀ ξ w : Pos d, 0 < (fderiv ℝ (fun t => Y (ξ,t)) w).det)
    (il : List (Fin d)) (y : Pos d) :
    pdList il (fun z => ∫ ξ, G (ξ,W (ξ,z)) /
      |(fderiv ℝ (fun t => Y (ξ,t)) (W (ξ,z))).det|) y =
      ∫ ξ, eval (genValPh Y G (ξ,W (ξ,y))) (DopList il H0pol) := by
  let F : Phase d → ℝ := fun p => G (p.1,W p) / |(fderiv ℝ (fun t => Y (p.1,t)) (W p)).det|
  have hF : ContDiff ℝ ∞ F := by
    have he : F = fun p => G (p.1,W p) *
        ((fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det := by
      funext p
      exact div_abs_det_eq (hY.differentiable (by simp)) (hW.differentiable (by simp)) hr p.1 p.2 (hp _ _) _
    rw [he]
    exact (hG.comp (contDiff_fst.prodMk hW)).mul ((contDiff_det_euclid d).comp
      ((hW.fderiv_right le_rfl).clm_comp contDiff_const))
  have hs : ∀ ξ : Pos d, ξ ∉ Prod.fst '' tsupport G → ∀ z, F (ξ,z) = 0 := by
    intro ξ hξ z
    have hz : G (ξ,W (ξ,z)) = 0 := by
      by_contra hn
      exact hξ ⟨_, subset_tsupport _ (Function.mem_support.2 hn), rfl⟩
    exact div_eq_zero_iff.mpr (.inl hz)
  refine (pdList_integral (hc.image continuous_fst) hF hs il y).trans ?_
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  let f := fun w => Y (ξ,w)
  let g := fun w => G (ξ,w)
  let v := fun z => W (ξ,z)
  have hf : ContDiff ℝ ∞ f := hY.comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hv : ContDiff ℝ ∞ v := hW.comp (contDiff_const.prodMk contDiff_id)
  have hn : ∀ w, (fderiv ℝ f w).det ≠ 0 := fun w => (hp ξ w).ne'
  have he : (fun z => F (ξ,z)) = fun z => evalAt f g (v z) H0pol := by
    funext z
    show g (v z) / |(fderiv ℝ f (v z)).det| = _
    rw [abs_of_pos (show 0 < (fderiv ℝ f (v z)).det from hp ξ _)]
    simp [evalAt, H0pol, genVal, pdList, div_eq_mul_inv]
  change pdList il (fun z => F (ξ,z)) y = evalAt f g (v y) (DopList il H0pol)
  rw [he, pdList_comp_inverse f v (fun w => evalAt f g w H0pol) hf
    (hv.differentiable (by simp)) (contDiff_evalAt hf hg hn _) hn (hr ξ) il y,
    DfunList_evalAt f g hf hg hn]

#print axioms inverse_smooth
#print axioms derivative_formula

end KineticRiesz.Pro.Top
end
