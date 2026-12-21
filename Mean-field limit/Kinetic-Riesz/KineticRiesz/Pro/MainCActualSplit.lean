module
public import KineticRiesz.Pro.MainCKeptTime
public import KineticRiesz.Pro.MainCSimultaneous
/-! The exact second-range and centered partner errors for the simultaneous choice. -/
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


open KineticRiesz.Impl.LaneC.PropGradientAux



theorem defect_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hR : Measurable (KR K χ R)) (U : ℝ × Phase d × Phase d → ℝ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      Equal.defect K χ R f U (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)

  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hD : Measurable (fun p : ℝ × Phase d × Phase d => (π p.1,p.2)) :=
    (hπ.comp measurable_fst).prodMk measurable_snd
  have hB : Measurable (fun p : ℝ × Phase d × Phase d => partner K χ R p.2) :=
    (measurable_const.prodMk (hR.comp (measurable_snd.fst.fst.sub measurable_snd.snd.fst))).prodMk
      (measurable_const.prodMk (hR.comp (measurable_snd.snd.fst.sub measurable_snd.fst.fst)))

  have hm := measurable_spatial_eval U hD hB
  exact hm.sub (dens_recenter_meas (f := F)
    (U := fun t => Equal.partnerDeriv K χ R U (π t)) hc.measurable hm)

theorem centered_identity (μ : Measure (Phase d)) (x y : Phase d → Phase d → ℝ)
    (z : Config d N) (a b c v : ℝ)
    (h : a - Equal.scalar N μ x - b = c - Equal.sameDev μ x z - v) :
    a - (Equal.scalar N μ (x-y) + Equal.scalar N μ y) - b =
      c - Equal.sameDev μ (x-y) z - (v + Equal.sameDev μ y z) := by
  have hx := principal_identity μ x y z a b c v h
  unfold Equal.scalar Equal.sameDev at *
  linear_combination hx

theorem centered_split (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) 
    {xs e a c₀ c₁ κ δ h₀ C : ℝ} {i N₀ : ℕ} {Cp : ℝ → ℝ}
    {Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    (hc : c₀ ≤ c₁)
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a) C Cp (Q N n))
    (N : ℕ) (L : ℕ → ℝ) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let W := activeCanon K χ ψ e c₀ c₁ κ a h₀ f (aAt a₀ Z) T Q i N₀
    let H := fun (N n : ℕ) => (N:ℝ)^(-shiftQ d xs c₀ c₁ (c N n))
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n)
      (inRange1 N c₀ (r n)) (Q N n)
    let P := fun N n => project (fun t => densMeas (f t)) (U N n)
    let Y := fun (N n : ℕ) => Mid.Y (N := N) K χ ψ (r i) (sourceScale N n) δ (H N n)
      (alpha d e) (r n) (b N n) f a₀ Z (h n)
    let R := fun n => (r n) ^ (0.46:ℝ)
    let E := fun N n => Equal.principal K χ (R n) f (U N n)
    let G := fun N n t => remainder (densMeas (f t)) (MainC.H K f (P N n) t)
    let V := fun N n t => pairG K χ ψ (r n) (b N n) (l N n) (inRange1 N c₀ (r n))
        (f t) (aAt a₀ Z t)

    let P₀ := fun n => pairStatistic (N := N) (P N n)
    let Df := fun n => Equal.defect K χ (R n) f (U N n)
    let μ := fun n t => Equal.scalar N (densMeas (f t)) (E N n t) +
      Equal.scalar N (densMeas (f t)) (Df n t)
    let V₀ := scaleForce (N := N) K χ f (W N) μ
    let D₀ := kept i N₀ N c₀
    let D₁ := kept i N₀ N c₁
    let A := fun n t (z : Config d N) => ustat (fluct (Kr K χ (r n)) (f t)) z -
        ustat (scoreA K χ ψ e (r n) f (aAt a₀ Z) T t) z -
        ustat (recenter (densMeas (f t)) (V N n t)) z
    let E₀ := fun n t => Equal.sameDev (N := N) (densMeas (f t)) (E N n t)
    let G₀ := fun n t => tripleStatistic (N := N) (G N n t)
    let J := fun n t (z : Config d N) =>
      Equal.sameDev (densMeas (f t)) (Df n t) z
    let S := fun n => if n ∈ D₀ then P₀ n else P₀ n + Y N n
    let cost := fun U : ℝ → Config d N → ℝ≥0∞ =>
      ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N
    cost (keptCost K D₁ L S V₀) ≤
    cost (fun t z => ∑ n ∈ D₁, ‖E₀ n t z‖ₑ) +
    (cost (fun t z => ∑ n ∈ D₀, ‖G₀ n t z‖ₑ) +
    (cost (fun t z => ∑ n ∈ D₀, clipLoss (L n) (V₀ n t z) (P₀ n (t,z))) +
    (cost (extraCost K D₀ D₁ L P₀ (Y N) V₀ G₀ J) +
    cost (fun t z => ∑ n ∈ D₁, ‖A n t z‖ₑ)))) := by

  intro r c sourceScale W H b l h U P Y R E G V P₀ Df μ V₀ D₀ D₁ A E₀ G₀ J S cost
  obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hj (n) (hn : n ∈ D₁) : Measurable (KR K χ (R n)) :=
    (hKR _ (hQ N n hn).hR (hQ N n hn).hR1).continuous.measurable
  have he (n) (hn : n ∈ D₁) : Measurable (fun p : ℝ × Phase d × Phase d =>
      E N n (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) :=
    (equal_slab hd hK2 hs hKb hr hw hf₀ hsol hZ (hj n hn) (U N n)).sub
      (defect_slab hd hK2 hs hKb hr hw hf₀ hsol hZ (hj n hn) (U N n))
  have hj' (n) (hn : n ∈ D₁) : Measurable (fun p : ℝ × Phase d × Phase d =>
      Df n (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) :=
    defect_slab hd hK2 hs hKb hr hw hf₀ hsol hZ (hj n hn) (U N n)
  refine kept_bound_time hK2 hf₀ hsol (kept_mono hc) L P₀ (Y N) V₀ A E₀ G₀ J
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have q := hQ N n hn
    exact (unshifted_derivative hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      q.hr (q.hl.trans_le q.hlb) (mem_kept.mp hn).1 q.hR q.hR1 q.hh q.hh1
      q.hr1 q.hb1 q.hl (inRange1 N c₀ (r n)) q.path).1
  · intro n hn
    have hn' := (Finset.mem_sdiff.mp hn).1
    have q := hQ N n hn'
    have hN : 0 < (N:ℝ) := by
      exact_mod_cast (show 0 < N by have := (mem_kept.mp hn').1; omega)
    exact Mid.Y_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ (by unfold r; positivity)
      (by unfold sourceScale; positivity) δ (by unfold H; positivity) (alpha d e)
      ha₀ hT hψ q.hr ⟨q.hl.trans_le q.hlb,q.hb1⟩ (h n) N
  · intro n hn
    have hW := canon_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hQ N n
    have hu := ustat_on_slab hd hK2 hs hKb hr hw hf₀ hsol hZ
      (Kr_continuous hχ hK2.continuousOn (hQ N n hn).hr).measurable N
    have hm : Measurable (fun t : ℝ => μ n (projIcc 0 (T:ℝ) T.2 t)) :=
      (measurable_const.mul (Equal.mean_slab (E := E N n) hf₀ hsol (he n hn))).neg.add
        (measurable_const.mul (Equal.mean_slab (E := Df n) hf₀ hsol (hj' n hn))).neg
    exact (hu.sub (stat_slab N (V := W N n) hW)).sub (hm.comp measurable_fst)
  · exact fun n hn => Equal.sameDev_slab N hf₀ hsol (E := E N n) (he n hn)
  · exact fun n _ => triple_slab hd hK2 hs hKb hr hw hf₀ hsol hZ (P N n) N
  · exact fun n hn => Equal.sameDev_slab N hf₀ hsol (E := Df n) (hj' n hn)
  · intro n hn
    have hu := Equal.unshifted_reduction hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      (mem_kept.mp hn).1 (hQ N n hn)
    filter_upwards [hu] with t ht
    filter_upwards [ht] with z hz
    have hW : W N n = canon K χ ψ e c₀ κ a h₀ f (aAt a₀ Z) T Q N n := ite_eq_left hn
    unfold V₀ scaleForce
    rw [hW]
    exact centered_identity (densMeas (f t)) (Equal.equalKernel K χ (R n) f (U N n) t)
      (Equal.defect K χ (R n) f (U N n) t) z _ _ _ _ hz

#print axioms centered_split
end KineticRiesz.Pro.MainC
