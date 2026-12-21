module
public import KineticRiesz.Pro.MainCActualSplit
public import KineticRiesz.Pro.MainCCombineCosts
public import KineticRiesz.Pro.MainCEqualEnvelope

/-! Actual corrected densities in the full exponent range. The first
range contributes an exponentially small clipping bound. Only the centered
partner defect and the two middle-range costs remain on the right. -/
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



theorem corrected_reduction (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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

    ∃ Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    ∃ M ≥ (0:ℝ), ∃ μ : ℕ → ℕ → ℝ → ℝ,
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let F := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (sourceScale N n) δ (alpha d e)
      (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z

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
    let S := fun N n => if n ∈ kept i N₀ N c₀ then pairStatistic (N := N) (P N n)
      else pairStatistic (P N n) + Y N n
    let S' := fun N n => if n ∈ kept i N₀ N c₁ then S N n else F N n
    let D := fun N => kept i N₀ N c₂

    let R := fun n => (r n) ^ (0.46:ℝ)
    let E := fun N n => Equal.principal K χ (R n) f (U N n)
    let G := fun N n t => remainder (densMeas (f t)) (MainC.H K f (P N n) t)

    let Df := fun N n => Equal.defect K χ (R n) f (U N n)
    let η := fun N n t => Equal.scalar N (densMeas (f t)) (E N n t) +
      Equal.scalar N (densMeas (f t)) (Df N n t)
    let J := fun N n t => Equal.sameDev (N := N) (densMeas (f t)) (Df N n t)
    shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ ∧
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) ∧
    (∀ N n t, |μ N n t| ≤ M) ∧
    (∀ N t, |∑ n ∈ kept i N₀ N c₁, μ N n t| ≤ M) ∧
    (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      μ N n t = η N n t) ∧
      ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      let Qm := fun N => corrected f (D N) (amplitude ξ m) (S' N)
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
        (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
        Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
          Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) +
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,

        extraCost K (kept i N₀ N c₀) (kept i N₀ N c₁) (amplitude ξ m)
          (fun n => pairStatistic (P N n)) (Y N) (scaleForce K χ f (W N) (η N))
          (fun n t => tripleStatistic (G N n t)) (J N) t z ∂prodLaw (f t) N) atTop := by
  intro θbar hθbar
  obtain ⟨e₂,xs,h₂,h₅,hε⟩ :=
    common_windows hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ θbar hθbar
  refine ⟨e₂,xs,h₂,h₅,?_⟩
  intro εbar hεbar
  obtain ⟨ε,hε',e,a,c₀,c₁,c₂,hrow,hκ⟩ := hε εbar hεbar
  refine ⟨ε,hε',e,a,c₀,c₁,c₂,hrow,?_⟩
  intro κbar hκbar
  obtain ⟨κ,hκ',hξ⟩ := hκ κbar hκbar
  refine ⟨κ,hκ',?_⟩
  intro ξbar hξbar
  obtain ⟨p,ξ,γ,hξ',hp,C,Cp,δ₁,hδ₁,hδ⟩ := hξ ξbar hξbar
  refine ⟨p,ξ,γ,hξ',hp,C,Cp,δ₁,hδ₁,?_⟩
  intro δ hδ'
  obtain ⟨hbar,hbar',hh⟩ := hδ δ hδ'
  obtain ⟨L,hL,hE⟩ := Equal.principal_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ'.1.le
  refine ⟨min (min hbar L) 1,lt_min (lt_min hbar' hL) zero_lt_one,?_⟩
  intro h₀ hh₀
  obtain ⟨hi,hL'⟩ := le_min_iff.mp (le_min_iff.mp hh₀.2).1
  have hh1 : h₀ ∈ Ioc (0:ℝ) 1 := ⟨hh₀.1,(le_min_iff.mp hh₀.2).2⟩
  obtain ⟨I,hI⟩ := hh h₀ ⟨hh₀.1,hi⟩
  obtain ⟨J,hJ⟩ := corrected_windows hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    (δ := δ) hrow hp hκ'.1 hh1
  obtain ⟨I',hclip1⟩ := first_clip hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    hp.toFirstPowers hh₀.1 C
  refine ⟨max (max I J) (max I' 1),?_⟩
  intro i h
  obtain ⟨hI',hJ'⟩ := max_le_iff.mp (max_le_iff.mp h).1
  obtain ⟨hcl,hi1⟩ := max_le_iff.mp (max_le_iff.mp h).2
  have hi2 : (2:ℝ)^(-(i:ℝ)) ≤ 1/2 :=
    ((dyadic_le_iff i 1).mpr hi1).trans (by norm_num [Real.rpow_neg])
  obtain ⟨Nmin,hNmin⟩ := hI i hI'
  refine ⟨Nmin,?_⟩
  intro N₀ hN₀
  obtain ⟨hshift,hclip,Q,hQ,htr,_⟩ := hNmin N₀ hN₀
  have hW := fun N n hn => (hQ N n hn).1
  obtain ⟨M,hM,μ,hμ,hzero,hpnt,hsum,heq⟩ := hE h₀ ⟨hh₀.1,hL'⟩ i N₀ C Cp Q hW
  have hsum' (N : ℕ) (t : ℝ) : |∑ n ∈ kept i N₀ N c₁, μ N n t| ≤ M := by
    have he := hsum N t
    rw [← Finset.sum_sdiff (kept_mono hp.hc2 : kept i N₀ N c₁ ⊆ kept i N₀ N c₂),
      Finset.sum_eq_zero (fun n hn => by rw [hzero N n (Finset.mem_sdiff.mp hn).2]; rfl),zero_add] at he
    exact he
  have hb := beta_of_windows (hp.hc.trans_le hp.hc1) hW
  have hcut := score_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    hp.toFirstPowers hb N₀ i hi1

  obtain ⟨Md,hMd,ν,hν,hzero',hpnt',hsum₂⟩ := Equal.defect_envelope hd hK2 hs hKb hr
    hw hf₀ ha₀ hT hsol hZ hχ hψ hp hh₀.1 i N₀ C Cp Q hW
  have hsν (N : ℕ) (t : ℝ) : |∑ n ∈ kept i N₀ N c₁, ν N n t| ≤ Md := by
    have he := hsum₂ N t
    rw [← Finset.sum_sdiff (kept_mono hp.hc2 : kept i N₀ N c₁ ⊆ kept i N₀ N c₂),
      Finset.sum_eq_zero (fun n hn => by rw [hzero' N n (Finset.mem_sdiff.mp hn).2]; rfl),zero_add] at he
    exact he
  let v := fun N n t => μ N n t + ν N n t
  have hv (N n t) : |v N n t| ≤ M + Md :=
    (abs_add_le _ _).trans (add_le_add (hpnt N n t) (hpnt' N n t))
  have hv' (N t) : |∑ n ∈ kept i N₀ N c₁, v N n t| ≤ M + Md := by
    unfold v
    rw [Finset.sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add (hsum' N t) (hsν N t))
  have hMM := add_nonneg hM hMd
  obtain ⟨Bc,hBc,hf⟩ := hclip1 i hcl N₀ Cp Q hW v (M+Md) hMM (fun N n _ t _ => hv N n t)
  obtain ⟨A,B',hA,hB,hall⟩ := hJ i hJ' N₀ hi2 hshift hclip C Cp Q hW v (M+Md)
    hMM (fun N t _ => hv' N t) (fun N n hn => (hQ N n hn).2.1)
  refine ⟨Q,M+Md,hMM,v,?_⟩
  intro r c sourceScale F W H b l h' U P Y S S' D R E G Df η JJ
  have hev (N n) (hn : n ∈ kept i N₀ N c₁) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), v N n t = η N n t := by
    filter_upwards [hμ N n hn,hν N n hn] with t ht ht'
    exact congrArg₂ (· + ·) ht ht'
  refine ⟨hshift,hW,hv,hv',hev,A,B'+Bc,hA,hB.trans (le_add_of_nonneg_right hBc),?_⟩
  intro m hm
  obtain ⟨h₁,h₂',h₃,h₄⟩ := hall m hm
  refine ⟨h₁,h₂',h₃,h₄.trans ?_⟩
  rw [add_mul B', ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hB) (Real.exp_pos _).le)
    (mul_nonneg hBc (Real.exp_pos _).le),add_assoc]
  refine add_le_add le_rfl (combine_costs hcut heq htr (hf m hm) ?_)
  intro N
  obtain ⟨hleft,hright⟩ := retained_ae (K := K) (χ := χ) (f := f)
    (μ := v N) (η := η N) (kept_mono hp.hc1) (amplitude ξ m)
    (fun n => pairStatistic (N := N) (P N n)) (S N) (W N) (hev N)
  dsimp only at hleft hright ⊢
  rw [hleft,hright]
  exact centered_split hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    (xs := xs) (δ := δ) hp.hc1 hW N (amplitude ξ m)

#print axioms corrected_reduction
end KineticRiesz.Pro.MainC
