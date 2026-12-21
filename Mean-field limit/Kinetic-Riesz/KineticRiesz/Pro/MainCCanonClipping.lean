module
public import KineticRiesz.Pro.MainCCanonClipLimit
public import KineticRiesz.Pro.MainCCanonClipSquare
public import KineticRiesz.Pro.MainCAllMom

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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

/- The dyadic threshold is chosen before the window family, the scalar
allowance, the clipping parameter and the particle number. -/
theorem first_clip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hh₀ : 0 < h₀)
    (C : ℝ) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ (N₀ : ℕ) (Cp : ℝ → ℝ)
      (Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n)) →
    ∀ (μ : ℕ → ℕ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
    (∀ N, ∀ n ∈ kept i N₀ N c₀, ∀ t ∈ Icc (0:ℝ) T, |μ N n t| ≤ M) →
    let W := activeCanon K χ ψ e c₀ c₁ κ a' h₀ f (aAt a₀ Z) T Q' i N₀
    let r := fun n : ℕ => (2 : ℝ)^(-(n : ℝ))
    let U := fun (N n : ℕ) => B K χ ψ f (aAt a₀ Z) (r n) (bb d e κ N (r n))
      (lam d e κ N (r n)) (h₀ * (r n)^a') (inRange1 N c₀ (r n)) (Q' N n)
    let P := fun N n => project (fun t => densMeas (f t)) (U N n)
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ m : ℕ, 1 ≤ m →
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ kept i N₀ N c₀,
      clipLoss (amplitude ξ m n) (scaleForce K χ f (W N) (μ N) n t z)
        (pairStatistic (P N n) (t,z)) ∂prodLaw (f t) N) atTop ≤
      ENNReal.ofReal (B' * Real.exp (-6 * (m:ℝ))) := by
  let L := rootCost C h₀ + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos rootCost_nonneg one_pos
  obtain ⟨i₀,j,hj,hj',hx⟩ := clip_pair_limit hsol hf₀ hpow.hξ hpow.hc (abs_nonneg e) hL
  obtain ⟨Cj,hCj,hmom⟩ := allmom hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hpow hh₀ C hj hj'
  obtain ⟨A₀,hA₀,hscale⟩ := score_scale hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow
  obtain ⟨_,_,hK⟩ := kr_bounds hd hs hK2 hKb hχ
  refine ⟨i₀,?_⟩
  intro i hi N₀ Cp Q' hQ μ M hM hμ W r U P
  have hβ := beta_of_windows (hpow.hc.trans_le hpow.hc1) hQ
  obtain ⟨D,δ,hD,hδ,hW⟩ :=
    canon_decay hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow hβ hh₀ hQ
  let R := 2*A₀+2*D+M
  let Y := fun N n t x y => P N n (t,x,y)
  let V : (N : ℕ) → ℕ → ℝ → Config d N → ℝ := fun N => scaleForce K χ f (W N) (μ N)
  refine ⟨(R^2+2)*2*(T:ℝ),by positivity,
    hx i hi N₀ R Cj (by unfold R; positivity) hCj.le Y V ?_ ?_ ?_⟩
  · intro N n hn
    have h := hQ N n (kept_mono hpow.hc1 hn)
    have hP := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ h.hr
      (h.hl.trans_le h.hlb) (mem_kept.mp hn).1 h.hR h.hR1 h.hh h.hh1 h.hr1 h.hb1 h.hl
      (inRange1 N c₀ (r n)) h.path).2.1
    exact (hP.continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1).2,mem_univ _⟩)).measurable
  · intro N n hn t ht
    have hn' := kept_mono hpow.hc1 hn
    have h := hQ N n hn'
    have hrn : 0 < r n := h.hr
    have htμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    obtain ⟨hc,h₂,hj₂⟩ := hmom (mem_kept.mp hn).1 (mem_kept.mp hn).2.2.2 h t ht
    have hg := (hsol.regular t ht).1
    have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) htμ
    have hkm := (Kr_continuous hχ hK2.continuousOn hrn).measurable
    have hscale' := hscale (r n) ⟨hrn,h.hr1⟩ t ht
    have hk := fluct_centered_bdd hg hgp hkm (hK (r n) hrn h.hr1).1
      (hscale'.trans_lt ENNReal.ofReal_lt_top)
    change IsCentered _ _ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨hc,h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hrn.le _))),hj₂,?_,?_⟩
    · have hWm := canon_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ (e := e) hQ N n
      have hfm := measurable_fluct hg hkm (measurable_force hg.continuous.measurable hkm)
      exact ((measurable_ustat (N := N) hfm).sub
        (measurable_ustat (slab_slice (W := W N n) hWm ht))).sub measurable_const
    · have hcW : IsCentered (densMeas (f t)) (densMeas (f t)) (W N n t) ∧
          eLpNorm (Function.uncurry (W N n t)) 2 ((densMeas (f t)).prod (densMeas (f t))) ≤
            ENNReal.ofReal (D*(r n)^δ) := by
        unfold W activeCanon
        rw [if_pos hn']
        exact hW N n hn' t ht
      refine (clip_square_stat (N := N) (by positivity) (by positivity) hM (hμ N n hn t ht)
        hk hcW.1 hscale' hcW.2).trans (ENNReal.ofReal_le_ofReal ?_)
      exact clip_square_cost hD hA₀.le hM hrn (h.hr1.trans (by norm_num)) hδ
  · intro n hn t ht
    have he : ∀ᶠ N in atTop, 2 ≤ N ∧ WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n)
        ((r n)^(0.46:ℝ)) (bb d e κ N (r n)) (lam d e κ N (r n)) (h₀ * (r n)^a') C Cp (Q' N n) := by
      filter_upwards [kept_eventually hn (hpow.hc.trans_le hpow.hc1) N₀] with N hN
      exact ⟨(mem_kept.mp hN).1,hQ N n hN⟩
    exact (fixed_ABJ hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ ht
      (P := fun N => Q' N n) he).2

#print axioms first_clip
end KineticRiesz.Pro.MainC
