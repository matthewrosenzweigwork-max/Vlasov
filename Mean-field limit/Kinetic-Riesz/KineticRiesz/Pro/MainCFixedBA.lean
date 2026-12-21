module
public import KineticRiesz.Pro.MainCFixedVel
public import KineticRiesz.Pro.MainCFixedG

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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem window_limit (hh : 0 < h) (ht : 0 ≤ t) {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hm : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc (max (t-h) 0) t))
    (hb : ∀ᶠ n in atTop, ∀ u ∈ Icc (max (t-h) 0) t, |F n u| ≤ C)
    (hl : ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
      Tendsto (fun n => F n u) atTop (𝓝 (G u))) :
    Tendsto (fun n => h⁻¹ * ∫ u in max (t-h) 0..t, F n u) atTop
      (𝓝 (h⁻¹ * ∫ u in max (t-h) 0..t, G u)) ∧
    Tendsto (fun n => ∫ u in max (t-h) 0..t, (1 - (t-u)/h) * F n u) atTop
      (𝓝 (∫ u in max (t-h) 0..t, (1 - (t-u)/h) * G u)) := by
  have hut : max (t-h) 0 ≤ t := max_le (by linarith) ht
  simp only [intervalIntegral.integral_of_le hut]
  have hi : Integrable (fun _ => C) (volume.restrict (Ioc (max (t-h) 0) t)) :=
    integrable_const _
  have hm' : ∀ᶠ n in atTop, AEStronglyMeasurable (F n)
      (volume.restrict (Ioc (max (t-h) 0) t)) :=
    hm.mono fun n hn => (hn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  constructor
  · exact (tendsto_integral_filter_of_dominated_convergence _ hm'
      (hb.mono fun n hn => (ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
        rw [Real.norm_eq_abs]; exact hn u (Ioc_subset_Icc_self hu)) hi hl).const_mul _
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi
      (hl.mono fun u hu => hu.const_mul _)
    · have hw : Continuous fun u : ℝ => 1 - (t-u)/h := by fun_prop
      exact hm'.mono fun n hn => hw.aestronglyMeasurable.mul hn
    · filter_upwards [hb] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h := Ioc_subset_Icc_self hu
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (triangular_weight_bound hh h)).trans (hn u h)


theorem fixed_BA (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (ht : t ∈ Icc (0:ℝ) T) {e κ c₀ : ℝ} {Cp : ℝ → ℝ}
    (hQ : ∀ᶠ N in atTop, 2 ≤ N ∧ WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R
      (bb d e κ N r) (lam d e κ N r) h C Cp (P N)) :
    let cut := fun N => inRange1 N c₀ r
    let AN := fun N : ℕ => A K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let BN := fun N : ℕ => B K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let A' := A K χ ψ f (aAt a₀ Z) r (r ^ beta e) 1 h false (freePair Z)
    let B' := B K χ ψ f (aAt a₀ Z) r (r ^ beta e) 1 h false (freePair Z)
    (∃ C' : ℝ, ∀ᶠ N in atTop, ∀ p, |AN N (t,p)| ≤ C' ∧ |BN N (t,p)| ≤ C') ∧
    (∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      Tendsto (fun N => AN N (t,p)) atTop (𝓝 (A' (t,p))) ∧
      Tendsto (fun N => BN N (t,p)) atTop (𝓝 (B' (t,p)))) := by
  intro cut AN BN A' B'
  obtain ⟨_,_,hW⟩ := hQ.exists
  have hbb := bb_eventually (d := d) e κ hW.hr
  have hb := Real.rpow_pos_of_pos hW.hr (beta e)
  have hb1 : r ^ beta e ≤ 1 := (le_max_left _ _).trans hW.hb1
  obtain ⟨M,_,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hW.hr hb hW.hr1 hb1 one_pos false
  let g := fun (N : ℕ) u => pairG K χ ψ r (bb d e κ N r) (lam d e κ N r) (cut N)
    (f u) (aAt a₀ Z u)
  let g' := fun u => pairG K χ ψ r (r ^ beta e) 1 false (f u) (aAt a₀ Z u)
  have hbg : ∀ᶠ N in atTop, ∀ u ∈ Icc (0:ℝ) T, ∀ x y, |g N u x y| ≤ M := by
    filter_upwards [hbb] with N hN
    intro u hu x y
    unfold g
    rw [hN]
    exact (cutoff_le_false hχ _ _ _).trans ((hGL u hu).1 x y)
  refine ⟨⟨max (M:ℝ) (M*h),?_⟩,?_⟩
  · filter_upwards [hbg] with N hN
    intro p
    have hba := pairBA_bound hW.hh ht hN (P N) p
    exact ⟨hba.2.trans (le_max_left _ _), hba.1.trans (le_max_right _ _)⟩


  · filter_upwards [free_ne hd hK2 hs hKb hr hw hf₀ hsol hZ ht h] with z hz
    let F := fun N u => g N u (P N t z u).1 (P N t z u).2
    let G := fun u => g' u (freePair Z t z u).1 (freePair Z t z u).2
    have hs' : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
    refine window_limit hW.hh ht.1 (F := F) (G := G) (C := M) ?_ ?_ ?_
    · filter_upwards [hQ] with n hn
      have hp := hn.2.path t ht
      have hc : ContinuousOn (P n t z) (Icc (max (t-h) 0) t) :=
        fun u hu => ((hp z).2 u hu).continuousWithinAt
      have hcg := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
        hW.hr (hn.2.hl.trans_le hn.2.hlb) (lam d e κ n r) (cut n)
      refine (hcg.comp_continuousOn (continuousOn_id.prodMk hc)).congr fun u hu => ?_
      have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 (hs' hu))
      simp only [Function.comp_apply,F,g,id_eq,he]
    · exact hbg.mono fun n hn u hu => hn u (hs' hu) _ _
    · obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
      filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with u hne hu
      have hu' := hs' (Ioc_subset_Icc_self hu)
      have hp := fixed_path hd hK2 hs hKb hr hw hsol hZ hχ ht hW.hR hW.hR1
        (P := P) (hQ.mono fun N hN => hN.2.path t ht) z (Ioc_subset_Icc_self hu)
      have he := cutoff_vanish (K := K) (ψ := ψ) (g := f u) (r := r) hχ
        (fun x => ((hG u hu').2.1.2.1 x).1) hb (hQ.mono fun N hN => hN.2.hl)
        lam_tendsto hp hne cut
      refine (((hGL u hu').2.continuous.continuousAt.tendsto.comp hp)).congr' ?_
      filter_upwards [he,hbb] with N hN hN'
      unfold F g
      rw [hN']
      exact hN.symm

#print axioms fixed_BA
end KineticRiesz.Pro.MainC
