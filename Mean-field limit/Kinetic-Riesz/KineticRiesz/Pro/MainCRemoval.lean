module
public import KineticRiesz.Pro.MainCCostSplit
public import KineticRiesz.Pro.MainCFineMaterial

/-! Apply the two integrated position-shift estimates to the actual
scaleResidual. No restriction on the first and second primitives is needed
for removing the third range. -/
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



theorem limsup_drop_zero {A B C : ℕ → ℝ≥0∞} (hA : Tendsto A atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, C n ≤ A n + B n) : limsup C atTop ≤ limsup B atTop := by
  have hh := limsup_add_enn h
  rwa [hA.limsup_eq, zero_add] at hh

theorem limsup_drop_three {A B C D E : ℕ → ℝ≥0∞}
    (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, E n ≤ A n + (B n + (C n + D n))) :
    limsup E atTop ≤ limsup D atTop := by
  exact (limsup_drop_zero (B := fun n => B n + (C n + D n)) hA h).trans
    ((limsup_drop_zero (B := fun n => C n + D n) hB (Eventually.of_forall fun _ => le_rfl)).trans
      (limsup_drop_zero hC (Eventually.of_forall fun _ => le_rfl)))

theorem fine_removal (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) 
    {e₂ xs ε e a c₀ c₁ c₂ κ p ξ γ δ h₀ : ℝ} {i N₀ : ℕ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hκ : 0 < κ) (hh₀ : h₀ ∈ Ioc (0:ℝ) 1)
    (hi : (2:ℝ)^(-(i:ℝ)) ≤ 1/2)
    (hshift : shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p i N₀)
    (hclip : ∀ m : ℕ, 1 ≤ m →
      let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
      let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
      let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
      let S := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (sourceScale N n) δ (alpha d e)
        (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0))
    (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (S : (N : ℕ) → ℕ → ℝ × Config d N → ℝ) (μ : ℕ → ℕ → ℝ → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hμ : ∀ N, ∀ t ∈ Icc (0:ℝ) T, |∑ n ∈ kept i N₀ N c₁, μ N n t| ≤ M) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let F := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (sourceScale N n) δ (alpha d e)
      (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z

    let W := activeCanon K χ ψ e c₀ c₁ κ a h₀ f (aAt a₀ Z) T Q i N₀
    let S' := fun N n => if n ∈ kept i N₀ N c₁ then S N n else F N n
    let μ' := fun N n => if n ∈ kept i N₀ N c₁ then μ N n else 0
    let V := fun N => scaleForce (N := N) K χ f (W N) (μ' N)
    (∀ N, ∀ n ∈ kept i N₀ N c₂ \ kept i N₀ N c₁,
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (S' N n)) ∧
    ∀ m : ℕ, 1 ≤ m →
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
        scaleResidual K f (kept i N₀ N c₂) (amplitude ξ m) (S' N) (V N)
          (finiteKernel K χ f i (endpoint i N₀ N c₂) (W N)) (M*m) t z
        ∂prodLaw (f t) N) atTop ≤
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
        keptCost K (kept i N₀ N c₁) (amplitude ξ m) (S N)
          (scaleForce K χ f (W N) (μ N)) t z ∂prodLaw (f t) N) atTop := by
  intro r c scale F W S' μ' V
  obtain ⟨hlip,herr⟩ := fine_material_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hrow hpow hκ hh₀ hi hshift
  let D := fun N => kept i N₀ N c₂ \ kept i N₀ N c₁
  have hsub (N) : kept i N₀ N c₁ ⊆ kept i N₀ N c₂ := kept_mono hpow.hc2
  have he (N) (n) (hn : n ∈ D N) : S' N n = F N n := if_neg (Finset.mem_sdiff.mp hn).2
  have hz (N) (n) (hn : n ∈ D N) : W N n = 0 ∧ μ' N n = 0 := by
    have hm := (Finset.mem_sdiff.mp hn).2
    exact ⟨if_neg hm,if_neg hm⟩
  have hS (N) (n) (hn : n ∈ D N) :
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (S' N n) := by
    rw [he N n hn]
    exact hlip N n hn
  refine ⟨hS,fun m hm => ?_⟩
  have hM' (N) (t) (ht : t ∈ Icc (0:ℝ) T) :
      |∑ n ∈ kept i N₀ N c₂, μ' N n t| ≤ M * m := by
    rw [← Finset.sum_sdiff (hsub N),Finset.sum_eq_zero (fun n hn => by rw [(hz N n hn).2]; rfl),zero_add]
    have eq : (∑ n ∈ kept i N₀ N c₁, μ' N n t) = ∑ n ∈ kept i N₀ N c₁, μ N n t :=
      Finset.sum_congr rfl (fun n hn => by simp only [μ', if_pos hn])
    rw [eq]
    exact (hμ N t ht).trans (le_mul_of_one_le_right hM (by exact_mod_cast hm))
  have hc₂ := hpow.hc.trans_le (hpow.hc1.trans hpow.hc2)
  have hcd : 1 < c₂ * ((d:ℝ) - (1+s)) :=
    hpow.htail.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow.hα _) hc₂.le)
  have htail := tail_tendsto hd hK2 hs hKb hr hw hf₀ hT hsol hχ hc₂ hcd
    (r := fun N => r (endpoint i N₀ N c₂)) ((endpoint_tail i N₀ c₂).mono
      (fun N h => ⟨by unfold r; positivity,h⟩))
  refine limsup_drop_three htail herr (hclip m hm) (Eventually.of_forall fun N => ?_)
  refine (scaleResidual_split hd hK2 hs hKb hr hw hf₀ hsol hZ hχ hpow.hc2 (W N)
    (μ' N) (amplitude ξ m) (S' N) (M*m) (hM' N) (hz N) (hS N)).trans ?_
  refine add_le_add le_rfl (add_le_add ?_ (add_le_add ?_ ?_))
  · refine lintegral_mono fun t => lintegral_mono fun z => Finset.sum_le_sum fun n hn => ?_
    dsimp only
    rw [he N n hn]
  · refine lintegral_mono fun t => lintegral_mono fun z => Finset.sum_le_sum fun n hn => ?_
    dsimp only
    rw [he N n hn]
  · refine lintegral_mono fun t => lintegral_mono fun z => Finset.sum_le_sum fun n hn => ?_
    simp only [S', μ', scaleForce, if_pos hn]
    exact le_rfl

#print axioms fine_removal
end KineticRiesz.Pro.MainC
