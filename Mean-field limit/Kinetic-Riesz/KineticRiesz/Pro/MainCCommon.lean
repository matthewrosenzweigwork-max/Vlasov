module
public import KineticRiesz.Pro.MainCShiftBounds
public import KineticRiesz.Pro.MainCClipThird
public import KineticRiesz.Pro.MainCCanonKernel

/-! Simultaneous version of first_range_sum. Keep the external upper bounds
at each choice to allow further second-range constraints. After fixing the
dyadic index we may increase the particle threshold arbitrarily. -/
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


theorem common_windows (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :

    ∀ θbar > 0, ∃ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θbar < e₂ ∧ e₂ < 5 - Real.sqrt 22) ∧
      (5 ≤ d → 0 < xs ∧ xs < min θbar (1/4) ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) ∧
    ∀ εbar > 0, ∃ ε ∈ Ioo (0:ℝ) εbar, ∃ e a c₀ c₁ c₂ : ℝ,
      IsTableRow d e₂ xs ε e a c₀ c₁ c₂ ∧
    ∀ κbar > 0, ∃ κ ∈ Ioo (0:ℝ) κbar,
    ∀ ξbar > 0, ∃ p ξ γ : ℝ, ξ < ξbar ∧ AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ ∧
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∃ Nmin : ℕ, ∀ N₀ ≥ Nmin,
    shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ ∧
    (∀ m : ℕ, 1 ≤ m →
      let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
      let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
      let M := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
      let S := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (M N n) δ (alpha d e)
        (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0)) ∧
    ∃ Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let R := fun n => r n ^ (0.46 : ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let P := fun N n => project μ (U N n)
    let V := fun N n => pairSource K χ ψ f (aAt a₀ Z) N (R n) (r n) (b N n) (l N n) (h n)
      (cut N n) (Q N n)
    let W := fun N n t => recenter (μ t) (fun x y => V N n t (x,y))
    let J := fun N n t => contract (μ t) (H K f (P N n) t)
    let G := fun N n t => remainder (μ t) (H K f (P N n) t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n) ∧
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) (P N n)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        IsCentered (μ t) (μ t) (J N n t) ∧ CanonicalThree (μ t) (G N n t) ∧
        ∀ᵐ z ∂prodLaw (f t) N,
          material K (pairStatistic (P N n)) t z =
            ustat (W N n t) z + ((N:ℝ)-1)⁻¹ * ustat (samePair K f (P N n) t) z +
            ((N:ℝ)-2) / (N-1) * ustat (J N n t) z + tripleStatistic (G N n t) z) ∧
    (Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₀, ‖tripleStatistic (G N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0)) ∧
    (∀ N m, ∑ n ∈ kept i N₀ N c₂, 2 * amplitude ξ m n ≤ (m:ℝ)) ∧
    (∀ (a' : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ) (m' : ℕ → ℕ → ℝ → ℝ) (M : ℝ),
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, |∑ j ∈ kept i N₀ N c₂, m' N j t| ≤ M) →
      Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z',
        ENNReal.ofReal (|ustat (fluct K (f t)) Z' -
          ustat (finiteKernel K χ f i (endpoint i N₀ N c₂) (a' N) t) Z' -
          (∑ j ∈ kept i N₀ N c₂, scaleForce K χ f (a' N) (m' N) j t Z')| - M)
            ∂prodLaw (f t) N) atTop (𝓝 0)) := by


  classical
  obtain ⟨C₃,hC₃,D,θP,hθP,P⟩ := pair_scale_cost hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
  obtain ⟨θS,hθS,S⟩ := shifted_inputs hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
  intro θbar hθbar
  let θ := min (min θbar (1/4)) (min θP θS)
  have hθ : 0 < θ := lt_min (lt_min hθbar (by norm_num)) (lt_min hθP hθS)
  obtain ⟨e₂,xs,h₂,h₅,hpow⟩ := choose_all_powers hd hr hθ
  have h2 (z : ℝ) (hz : θ ≤ z) (h : d = 2) :
      s ≤ e₂ ∧ 5 - Real.sqrt 22 - z < e₂ ∧ e₂ < 5 - Real.sqrt 22 :=
    ⟨(h₂ h).1,lt_of_le_of_lt (sub_le_sub_left hz _) (h₂ h).2.1,(h₂ h).2.2⟩
  have h5 (z : ℝ) (hz : θ ≤ z) (h : 5 ≤ d) :
      0 < xs ∧ xs < z ∧ s ≤ ((d : ℝ) - 1) / 2 - xs :=
    ⟨(h₅ h).1,(h₅ h).2.1.trans_le hz,(h₅ h).2.2⟩
  have hP : θ ≤ θP := le_trans (min_le_right _ _) (min_le_left _ _)
  have hS : θ ≤ θS := le_trans (min_le_right _ _) (min_le_right _ _)
  have hB : θ ≤ min θbar (1/4) := min_le_left _ _
  obtain ⟨εP,hεP,P⟩ := P e₂ xs (h2 _ hP) (h5 _ hP)
  obtain ⟨εS,hεS,S⟩ := S e₂ xs (h2 _ hS) (h5 _ hS)
  refine ⟨e₂,xs,h2 _ (hB.trans (min_le_left _ _)),h5 _ hB,fun εbar hεbar => ?_⟩
  obtain ⟨ε,hε,e,a,c₀,c₁,c₂,hrow,hpow⟩ := hpow _ (lt_min hεbar (lt_min hεP hεS))
  obtain ⟨hε',hε''⟩ := lt_min_iff.mp hε.2
  obtain ⟨κP,hκP,P⟩ := P ε ⟨hε.1,(lt_min_iff.mp hε'').1⟩ e a c₀ c₁ c₂ hrow
  obtain ⟨κS,hκS,S⟩ := S ε ⟨hε.1,(lt_min_iff.mp hε'').2⟩ e a c₀ c₁ c₂ hrow
  obtain ⟨κF,ξF,hκF,hξF,F⟩ := fine_primitive_clipping_sum hd hK2 hs hKb hr hw hf₀ ha₀
    hT hsol hZ hχ hψ (h5 _ (hB.trans (min_le_right _ _))) hrow
  refine ⟨ε,⟨hε.1,hε'⟩,e,a,c₀,c₁,c₂,hrow,fun κbar hκbar => ?_⟩
  obtain ⟨κ,hκ,hpow⟩ := hpow _ (lt_min (lt_min hκbar hκP) (lt_min hκS hκF))
  obtain ⟨hκ',hκ''⟩ := lt_min_iff.mp hκ.2
  refine ⟨κ,⟨hκ.1,(lt_min_iff.mp hκ').1⟩,fun ξbar hξbar => ?_⟩
  obtain ⟨p,ξ,γ,hξ,hall⟩ := hpow _ (lt_min hξbar hξF)
  have hpw := hall.toFirstPowers
  obtain ⟨C,Cp,HP,hHP,P⟩ := P κ ⟨hκ.1,(lt_min_iff.mp hκ').2⟩
  obtain ⟨δS,hδS,S⟩ := S κ ⟨hκ.1,(lt_min_iff.mp hκ'').1⟩
  obtain ⟨δF,hδF,F⟩ := F κ ⟨hκ.1,(lt_min_iff.mp hκ'').2⟩ ξ ⟨hpw.hξ,(lt_min_iff.mp hξ).2⟩
  refine ⟨p,ξ,γ,(lt_min_iff.mp hξ).1,hall,C,Cp,min δS δF,lt_min hδS hδF,fun δ hδ => ?_⟩
  obtain ⟨HS,hHS,S⟩ := S δ ⟨hδ.1,(lt_min_iff.mp hδ.2).1⟩
  obtain ⟨HF,hHF,F⟩ := F δ ⟨hδ.1,(lt_min_iff.mp hδ.2).2⟩
  refine ⟨min HP (min HS HF),lt_min hHP (lt_min hHS hHF),fun h₀ hh₀ => ?_⟩
  obtain ⟨hP',hSF⟩ := le_min_iff.mp hh₀.2
  obtain ⟨rP,hrP,NP,hscale⟩ := P h₀ ⟨hh₀.1,hP'⟩
  obtain ⟨rS,hrS,S⟩ := S h₀ ⟨hh₀.1,(le_min_iff.mp hSF).1⟩
  obtain ⟨rF,hrF,F⟩ := F h₀ ⟨hh₀.1,(le_min_iff.mp hSF).2⟩
  obtain ⟨i₀,hi₀⟩ := exists_dyadic_lt (lt_min hrP (lt_min hrS hrF))
  obtain ⟨j₀,hj₀⟩ := choose_cutoff hpw.hξ
  have hmixed :
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → d = 3 → ∀ N₀ : ℕ, ∀ (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let R := fun n => r n ^ (0.46 : ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let P := fun N n => project μ (U N n)
    let G := fun N n t => remainder (μ t) (H K f (P N n) t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₀, ‖tripleStatistic (G N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
    by_cases h3 : d = 3
    · obtain ⟨j,hj⟩ := mixed_three_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ
        hχ hψ h3 hrow hpw hh₀.1
      exact ⟨j,fun i hi _ => hj i hi⟩
    · exact ⟨0,fun _ _ h => (h3 h).elim⟩
  obtain ⟨k₀,hk₀⟩ := hmixed
  refine ⟨max i₀ (max j₀ k₀),fun i hi => ?_⟩
  obtain ⟨hii,hjk⟩ := max_le_iff.mp hi
  obtain ⟨hij,hik⟩ := max_le_iff.mp hjk
  obtain ⟨hrP',hrSF⟩ := lt_min_iff.mp (hi₀ i hii)
  obtain ⟨NS,S⟩ := S i (lt_min_iff.mp hrSF).1.le p hpw.hp.1 hpw.hp.2.le hpw.hpd
  refine ⟨max NS NP,fun N₀ hN₀ => ?_⟩
  obtain ⟨hNS,hNP⟩ := max_le_iff.mp hN₀
  refine ⟨S N₀ hNS,F i (lt_min_iff.mp hrSF).2.le N₀,?_⟩
  choose! Q hQ using fun (N n : ℕ) (hn : n ∈ kept i N₀ N c₁) =>
    hscale N (hNP.trans (mem_kept.mp hn).2.1) (mem_kept.mp hn).1 n
      (lt_min_iff.mp (hi₀ n (hii.trans (mem_kept.mp hn).2.2.1))).1.le (mem_kept.mp hn).2.2.2
  refine ⟨Q,?_⟩
  intro r R b l h cut U μ P V W J G
  refine ⟨fun N n hn => ⟨(hQ N n hn).1,(hQ N n hn).2.1,(hQ N n hn).2.2.1⟩,?_,?_,?_⟩
  · by_cases hd3 : d = 3
    · exact hk₀ i hik hd3 N₀ C Cp Q (fun N n hn => (hQ N n hn).1)
    refine dyadic_decay_tendsto (C := tripleConst C₃ (D p) h₀ p Cp)
      hpw.hc hpw.hγ hpw.hp.1.le hf₀ hsol
      (U := fun N n t => tripleStatistic (N := N) (G N n t)) (Eventually.of_forall fun N n hn => ?_)
    have hNr := (mem_kept.mp hn).2.2.2
    have hN := (mem_kept.mp hn).1
    have hwin := hQ N n (kept_mono hpw.hc1 hn)
    have hc := hwin.2.2.2 p hpw.hp hpw.hpd
    refine ⟨hNr,?_⟩
    filter_upwards [hc] with t ht
    refine ht.trans (thirdCost_decay hN hh₀.1.le hC₃.le (lt_trans zero_lt_one hpw.hp.1) Cp ?_
      hwin.1.hr (by linarith [hwin.1.hr1]) hNr)
    exact fun c hc => ⟨(hpw.hbound c ⟨hc.1,hc.2.trans hpw.hc1⟩).1,hpw.hcoarse hd3 c hc⟩
  · exact fun N m => hj₀ _ (fun j hj => hij.trans (mem_kept.mp hj).2.2.1) m
  · intro a' m' M hm
    have hc₂ := hpw.hc.trans_le (hpw.hc1.trans hpw.hc2)
    have hcd : 1 < c₂ * ((d:ℝ) - (1+s)) :=
      hpw.htail.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hpw.hα _) hc₂.le)
    exact unmatched_tendsto hd hK2 hs hKb hr hw hf₀ hT hsol hχ hc₂ hcd
      (fun N => endpoint_ge i N₀ N c₂) (endpoint_tail i N₀ c₂) a' m' hm

#print axioms common_windows
end KineticRiesz.Pro.MainC
