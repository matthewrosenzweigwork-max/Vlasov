module
public import KineticRiesz.Pro.MainCRemoval
public import KineticRiesz.Pro.MainCQuantitative
public import KineticRiesz.Pro.MainCMidMaterial
public import KineticRiesz.Pro.MainCCanonKernel

/-! The corrected laws built from the projected pair, velocity displacement and
position displacement. The remaining cost is displayed explicitly. -/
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




theorem corrected_windows (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) 
    {e₂ xs ε e a c₀ c₁ c₂ κ p ξ γ δ h₀ : ℝ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hκ : 0 < κ) (hh₀ : h₀ ∈ Ioc (0:ℝ) 1)
    :
    ∃ n₀ : ℕ, ∀ i ≥ n₀, ∀ N₀ : ℕ,
    (2:ℝ)^(-(i:ℝ)) ≤ 1/2 →
    shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ →
    (∀ m : ℕ, 1 ≤ m →
      let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
      let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
      let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
      let S := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (sourceScale N n) δ (alpha d e)
        (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0)) →
    ∀ (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a) C Cp (Q N n))  →
    ∀ (μ : ℕ → ℕ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
    (∀ N, ∀ t ∈ Icc (0:ℝ) T, |∑ n ∈ kept i N₀ N c₁, μ N n t| ≤ M) →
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
    (∀ N, ∀ n ∈ kept i N₀ N c₁, LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ)
      (pairStatistic (N := N) (P N n))) →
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
        keptCost K (kept i N₀ N c₁) (amplitude ξ m) (S N)
          (scaleForce K χ f (W N) (μ N)) t z ∂prodLaw (f t) N) atTop := by

  obtain ⟨n₀,htest⟩ := corrected_estimate hd hK2 hs hKb hr hw hf₀ hT0 hsol hpow.hξ
  refine ⟨n₀,?_⟩
  intro i hi N₀ hi' hshift hclip C Cp Q hQ μ M hM hμ
  intro r c sourceScale F W H b l h U P Y S S' D hP
  obtain ⟨hfine,hR⟩ := fine_removal hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    hrow hpow hκ hh₀ hi' hshift hclip Q S μ M hM hμ
  have hS (N n) (hn : n ∈ D N) :
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (S' N n) := by
    by_cases hm : n ∈ kept i N₀ N c₁
    · have hq := hQ N n hm
      have hpair := hP N n hm
      simp only [S',ite_eq_left hm,S]
      split
      · exact hpair
      have hp : 0 < (N:ℝ) := by
        exact_mod_cast (show 0 < N by have := (mem_kept.mp hm).1; omega)
      have hY : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (Y N n) :=
        Mid.Y_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ (by unfold r; positivity)
          (by unfold sourceScale; positivity) δ (by unfold H; positivity) (alpha d e)
          ha₀ hT hψ hq.hr ⟨hq.hl.trans_le hq.hlb,hq.hb1⟩ (h n) N
      exact locallyLipschitzOn_iff_restrict.mpr (hpair.restrict.add hY.restrict)
    · exact hfine N n (Finset.mem_sdiff.mpr ⟨hn,hm⟩)
  let μ' := fun N n => if n ∈ kept i N₀ N c₁ then μ N n else 0
  let bN := fun N (t : ℝ) => finiteKernel K χ f i (endpoint i N₀ N c₂) (W N)
    (projIcc 0 (T:ℝ) T.2 t)
  let V := fun N => scaleForce (N := N) K χ f (W N) (μ' N)
  have hD (N j) (hj : j ∈ D N) : n₀ ≤ j := hi.trans (mem_kept.mp hj).2.2.1
  obtain ⟨b,L,hL,hm,hb⟩ := canon_kernel hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ
    hχ hψ hpow.toFirstPowers hh₀.1 hQ
  obtain ⟨A,B,hA,hB,hE⟩ := htest D hD S' hS V bN b L M hL hM hm hb

  refine ⟨A,B,hA,hB,?_⟩
  intro m hm'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hE m hm'
  refine ⟨h₁,h₂,h₃,h₄.trans (add_le_add le_rfl ((le_of_eq ?_).trans (hR m hm')))⟩
  apply congrArg (fun u : ℕ → ℝ≥0∞ => limsup u atTop)
  funext N
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  unfold scaleResidual bN
  rw [hπ]

#print axioms corrected_windows
end KineticRiesz.Pro.MainC
