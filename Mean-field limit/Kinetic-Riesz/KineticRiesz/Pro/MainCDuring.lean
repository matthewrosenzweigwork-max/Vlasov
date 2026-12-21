module
public import KineticRiesz.Pro.MainCBLip
public import KineticRiesz.Impl.LaneC.LemPairDeriv

/-! Time variations of the primitive along a fixed characteristic.
The lower moving endpoint gives zero even at the transition time. -/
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

theorem window_on {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 < h)
    (x : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (window g h) (g x - h⁻¹ * ∫ u in max (x-h) 0..x, g u) S x := by
  have hr : HasDerivWithinAt (window g h) (g x - h⁻¹ * ∫ u in max (x-h) 0..x, g u)
      (Ici x) x := by
    rcases le_or_gt h x with hx|hx
    · have hd := weighted_moving hg ((hasDerivAt_id' x).sub_const h) hh (Or.inr rfl)
      rw [max_eq_left (by linarith : 0 ≤ x-h)]
      refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rw [window, max_eq_left (by linarith [mem_Ici.mp hy] : 0 ≤ y-h)]
      · rw [window, max_eq_left (by linarith : 0 ≤ x-h)]
    · have hd := weighted_moving hg (hasDerivAt_const x (0 : ℝ)) hh (Or.inl rfl)
      rw [max_eq_right (by linarith : x-h ≤ 0)]
      refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [gt_mem_nhds hx] with y hy
      rw [window, max_eq_right (by linarith : y-h ≤ 0)]
  exact ((window_left hg hh x).union hr).mono fun y _ => le_total y x

theorem pairB_during (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hF : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R))
    (hG : Continuous (fun z : ℝ × Phase d × Phase d =>
      pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 z.1)) (a z.1) z.2.1 z.2.2))
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R (max (t-2*h) 0) t P) (z : Phase d × Phase d) :
    ∀ v ∈ Icc (max (t-h) 0) t, HasDerivWithinAt
      (fun w => B K χ ψ f a r b lam h c Q (w, P z w))
      (pairG K χ ψ r b lam c (f v) (a v) (P z v).1 (P z v).2 -
        A K χ ψ f a r b lam h c Q (v,P z v))
      (Icc (max (t-h) 0) t) v := by
  let l := max (t-2*h) 0
  have hlt : l ≤ t := max_le (by linarith) ht.1
  have hl0 : 0 ≤ l := le_max_right _ _
  have hPc : ContinuousOn (P z) (Icc l t) := fun u hu => ((hP z).2 u hu).continuousWithinAt
  let γ := fun u => P z (projIcc l t hlt u)
  have hγ : Continuous γ := hPc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc l t hlt u).2
  let g := fun u => pairG K χ ψ r b lam c (f (projIcc 0 (T:ℝ) T.2 u)) (a u) (γ u).1 (γ u).2
  have hg : Continuous g := by
    have hcomp := hG.comp (continuous_id.prodMk hγ)
    exact hcomp
  have hgg (u : ℝ) (hu : u ∈ Icc l t) :
      g u = pairG K χ ψ r b lam c (f u) (a u) (P z u).1 (P z u).2 := by
    have hu' : u ∈ Icc (0:ℝ) T := Icc_subset_Icc hl0 ht.2 hu
    have e : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
    have e' : (projIcc l t hlt u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem hlt hu)
    simp only [g, γ, e, e']
  have hident (v : ℝ) (hv : v ∈ Icc (max (t-h) 0) t) (u : ℝ) (hu : u ∈ uIcc (max (v-h) 0) v) :
      pairG K χ ψ r b lam c (f u) (a u) (Q v (P z v) u).1 (Q v (P z v) u).2 = g u := by
    have hv' : v ∈ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2 hv
    rw [uIcc_of_le (max_le (by linarith) hv'.1)] at hu
    have hlv : l ≤ max (v-h) 0 := max_le_max (by linarith [(le_max_left _ _).trans hv.1]) le_rfl
    have hF' : ∀ w ∈ Ioc (max (v-h) 0) v, LipschitzWith L (vlasovForce K (f w)) :=
      fun w hw => hF w ⟨(le_max_right _ _).trans hw.1.le, hw.2.trans hv'.2⟩
    have hpath := path_overlap hF' hKR hN hP (hQ v hv') hlv hv.2 z u hu
    rw [hpath, hgg u (Icc_subset_Icc hlv hv.2 hu)]
  have hB (v : ℝ) (hv : v ∈ Icc (max (t-h) 0) t) :
      B K χ ψ f a r b lam h c Q (v, P z v) = window g h v := by
    unfold B pairB window
    exact intervalIntegral.integral_congr fun u hu => congrArg ((1-(v-u)/h) * ·) (hident v hv u hu)
  intro v hv
  have hA : A K χ ψ f a r b lam h c Q (v,P z v) = h⁻¹ * ∫ u in max (v-h) 0..v, g u := by
    unfold A pairA
    exact congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr (hident v hv))
  have hd := window_on hg hh v (Icc (max (t-h) 0) t)
  have hsub : Icc (max (t-h) 0) t ⊆ Icc l t :=
    Icc_subset_Icc (max_le_max (by linarith) le_rfl) le_rfl
  rw [hgg v (hsub hv), ← hA] at hd
  exact hd.congr hB (hB v hv)

#print axioms pairB_during
end KineticRiesz.Pro.MainC
