module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCEqualLLN
public import KineticRiesz.Impl.LaneC.LemPairMeas
public import KineticRiesz.Impl.LaneB.LemStatsD2

/-!
Line 233, manuscript lines 1555–1564 and 1796–1825.
The regularized partner is projected after differentiating the unprojected
primitive. The Newton kick acts on the projected primitive.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

def partnerDeriv (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) :=
  spatial U t (x,y) (partner K χ R (x,y))

def equalKernel (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ)
    (x y : Phase d) :=
  samePair K f (project (fun u => densMeas (f u)) U) t x y -
    recenter (densMeas (f t)) (partnerDeriv K χ R U t) x y

def scalar (N : ℕ) (μ : Measure (Phase d)) (E : Phase d → Phase d → ℝ) :=
  -((N:ℝ) / (N-1) * pairMean μ E)

theorem partnerDeriv_meas (hR : Continuous (KR K χ R)) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) :
    Measurable (Function.uncurry (partnerDeriv K χ R U t)) := by
  have hm : Continuous (partner K χ R) := by unfold partner; fun_prop
  have h1 : Measurable fun p : Phase d × Phase d =>
      (fderiv ℝ U (t,p), ((0:ℝ),partner K χ R p)) :=
    ((measurable_fderiv ℝ U).comp (measurable_const.prodMk measurable_id)).prodMk
      (measurable_const.prodMk hm.measurable)
  exact isBoundedBilinearMap_apply.continuous.measurable.comp h1

theorem partnerDeriv_bound {C D : ℝ} (hC : 0 ≤ C)
    (hl : ∀ p q, |U (t,p)-U (t,q)| ≤ C * ‖p-q‖)
    (hD : ∀ x, ‖KR K χ R x‖ ≤ D) (x y : Phase d) :
    |partnerDeriv K χ R U t x y| ≤ C * D := by
  refine (spatial_bound hC hl (x,y) (partner K χ R (x,y))).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  simp only [partner,Prod.norm_def,norm_zero,max_le_iff]
  exact ⟨⟨hD₀,hD _⟩,⟨hD₀,hD _⟩⟩

theorem recenter_mul (μ : Measure (Phase d)) (c : ℝ) (F : Phase d → Phase d → ℝ) :
    recenter μ (fun x y => c * F x y) = fun x y => c * recenter μ F x y := by
  funext x y
  simp only [recenter, integral_const_mul]
  ring

theorem ustat_eq_ae (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (N : ℕ)
    {F G : Phase d → Phase d → ℝ}
    (h : Function.uncurry F =ᵐ[μ.prod μ] Function.uncurry G) :
    ustat (N := N) F =ᵐ[sameProd μ N] ustat G := by
  let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hD : ∀ᵐ Z ∂sameProd μ N, ∀ q ∈ D, F (Z q.1) (Z q.2) = G (Z q.1) (Z q.2) :=
    (Filter.eventually_all_finset D).2 fun q hq =>
      ae_pair μ (Finset.mem_filter.mp hq).2 (Q := fun p => F p.1 p.2 = G p.1 p.2) h
  filter_upwards [hD] with Z hZ
  unfold ustat
  exact congrArg (_ * ·) (Finset.sum_congr rfl hZ)

theorem source_split {s CK e c₀ C : ℝ} {Cp : ℝ → ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) :
    let cut := inRange1 N c₀ r
    let a := aAt a₀ Z
    let U := B K χ ψ f a r b l h cut Q
    let V := pairSource K χ ψ f a N R r b l h cut Q
    let g := pairG K χ ψ r b l cut (f t) (a t)
    let μ := fun t => densMeas (f t)
    recenter (μ t) (fun x y => V t (x,y)) = fun x y =>
      recenter (μ t) g x y - project μ (A K χ ψ f a r b l h cut Q) (t,x,y) -
      ((N:ℝ)-1)⁻¹ * recenter (μ t) (partnerDeriv K χ R U t) x y := by
  intro cut a U V g μ
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨L, _, hL, _⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CR, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hb := hQ.hl.trans_le hQ.hlb
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb l cut
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
    hQ.hr1 hQ.hb1 hQ.hl cut
  have hlip := pairB_phase_lip hN hQ.hh ht hL (hKR R hQ.hR hQ.hR1) hG hQ.path hGL
  have hpos := pairLip_nonneg L (CR * R ^ (-(2+s))).toNNReal LG hQ.hh
  have hbound := partnerDeriv_bound hpos hlip (norm_KR_le hd hs hKb hχ hQ.hR hQ.hR1)
  have hm := partnerDeriv_meas (hKR R hQ.hR hQ.hR1).continuous U t
  let Y := fun x y => A K χ ψ f a r b l h cut Q (t,x,y)
  have hY : StronglyMeasurable (Function.uncurry Y) := by
    obtain ⟨_,_,hGa⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
    obtain ⟨_,hSB⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
    have hsub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
    have hRS (u) (hu : u ∈ Icc (max (t-h) 0) t) :
        Continuous fun z => ψ (a u z / b) • velScore (f u) z := by
      obtain ⟨_,hu'⟩ := (hSB b ⟨hb,hQ.hb1⟩ u (hsub hu)).1
      exact hu'.continuous
    exact (pairB_pairA_measurable (cutoff := cut) (lam := l) hχ hK2.continuousOn hQ.hr
      (hQ.path t ht) (fun u hu => hL u (hsub hu)) (hKR R hQ.hR hQ.hR1) hN hQ.hh
      (max_le (sub_le_self _ hQ.hh.le) ht.1) (by linarith [le_max_left (t-h) 0])
      (fun u hu => (hGa u (hsub hu)).1.continuous) hRS
      (fun u hu => (hGL u (hsub hu)).1)).2.stronglyMeasurable
  have hYb (x y) : |Y x y| ≤ M :=
    (pairBA_bound hQ.hh ht (fun u hu => (hGL u hu).1) Q (x,y)).2
  let c := ((N:ℝ)-1)⁻¹
  have hg : StronglyMeasurable (Function.uncurry g) := (hGL t ht).2.continuous.stronglyMeasurable
  have hgb := (hGL t ht).1
  have hD := recenter_sub_bdd (μ := μ t) (V := g) (W := Y) hg hgb hY hYb
  have hV := recenter_sub_bdd (μ := μ t) (V := fun x y => g x y - Y x y)
    (W := fun x y => c * partnerDeriv K χ R U t x y) (hg.sub hY)
    (fun x y => (abs_sub _ _).trans (add_le_add (hgb x y) (hYb x y)))
    (measurable_const.mul hm).stronglyMeasurable
    (fun x y => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hbound x y) (abs_nonneg c)))
  rw [hD,recenter_mul] at hV
  exact hV

#print axioms source_split
end KineticRiesz.Pro.MainC.Equal
