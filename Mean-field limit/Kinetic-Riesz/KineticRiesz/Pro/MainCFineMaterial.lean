module
public import KineticRiesz.Pro.MainCFineScale
public import KineticRiesz.Pro.MainCFineInputs

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem fine_material_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε a c₀ c₁ c₂ κ p ξ γ δ h₀ : ℝ} {i N₀ : ℕ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hκ : 0 < κ) (hh₀ : h₀ ∈ Ioc (0:ℝ) 1)
    (hi : (2:ℝ)^(-(i:ℝ)) ≤ 1/2)
    (hshift : shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p i N₀) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let M := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let S := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (M N n) δ (alpha d e)
      (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Zf
    (∀ N, ∀ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (S N n)) ∧
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
      ∑ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
        ‖ustat (fluct (Kr K χ (r n)) (f t)) Z - material K (S N n) t Z‖ₑ
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  intro r c M S
  have hr₀ : 0 < r i := by unfold r; positivity
  have hrr (n : ℕ) (hn : i ≤ n) : r n ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by unfold r; positivity, ((dyadic_le_iff _ _).mpr hn).trans hi⟩
  constructor
  · intro N n hn
    obtain ⟨hn₂,hn₁⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN,h0,hni,h₂⟩ := mem_kept.mp hn₂
    have h₁ : r n < (N:ℝ)^(-c₁) := lt_of_not_ge fun he => hn₁ (mem_kept.mpr ⟨hN,h0,hni,he⟩)
    obtain ⟨hM,hh,hb,_⟩ := Fine.scale_bounds hs hrow hpow hκ hh₀ hN (hrr n hni) h₂ h₁
    exact Fine.fine_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ
      (hrr n hni).1 hb δ (alpha d e) hh.1 N
  obtain ⟨E,G,g,hE,hG,hg,hinputs⟩ := Fine.third_inputs hrow hpow hshift
  obtain ⟨L,hL,herr⟩ := Fine.total_rate hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hpow.hα
  obtain ⟨C,hC,hc⟩ := fine_C_error hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hpow.hα
  obtain ⟨_,_,hσ⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine Fine.sum_interval hK2 hf₀ hsol hχ (S := S)
    (C := C*3+(G+L*E*8)) (hpow.hc.trans_le (hpow.hc1.trans hpow.hc2))
    (lt_min (by norm_num : (0:ℝ)<0.0001) hg) ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN₀
  intro hN n hn h₂ h₁
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hM,hh,hb,hD,hA⟩ := Fine.scale_bounds hs hrow hpow hκ hh₀ hN (hrr n hn) h₂ h₁
  have hmat := Fine.fine_material hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ
    (hrr n hn).1 hb δ (alpha d e) hh.1 hN
  filter_upwards [ae_restrict_mem measurableSet_Icc,hmat] with t ht hm
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  obtain ⟨hco,hg'⟩ := hinputs N hN₀ hN n hn h₂ h₁ t ht
  have hme : M N n = (N:ℝ)^(-posM d) := by
    unfold M c
    rw [shiftM_eq_posM (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N) (hrr n hn).1 h₁]
  change 0 < M N n at hM
  rw [← hme] at hg' hco
  have h₁' := hc N hN _ (hrr n hn) _ hb t ht
  have hr' := herr (r i) (M N n) δ _ _ _ p E t N hr₀ hM (hrr n hn) hb hh hE ht hN hco
  have hm' := Fine.endpoint_meas (N := N) (a₀ := a₀) (Zf := Zf)
    hK2 hχ hψ (hrr n hn).1 (hsol.regular t ht).1 (hσ t ht).1.continuous
      (fun z => (ha₀.2.1 _).1) hb.1
  exact (Fine.combine_errors hm' hm h₁' hg' hr').trans
    (Fine.combine_rates hN1 hC hL hE hG hA hD le_rfl)

#print axioms fine_material_sum
end KineticRiesz.Pro.MainC
