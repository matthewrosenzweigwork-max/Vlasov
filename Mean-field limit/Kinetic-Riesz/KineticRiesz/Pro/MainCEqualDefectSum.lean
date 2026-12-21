module
public import KineticRiesz.Pro.MainCEqualRows
public import KineticRiesz.Pro.MainCEqualDecay
public import KineticRiesz.Pro.MainCEqualEnvelope
public import KineticRiesz.Pro.MainCDecaySum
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


open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux

/- The partner projection in two dimensions.  The averaging gain is
square root N divided by N−1.  Both conditional derivative estimates
use the same constants, window and cutoff as the principal term. -/
theorem defect_sum {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hκ : 0 ≤ κ) :
    ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
    ∀ (i N₀ : ℕ) (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let R := fun n => r n ^ (0.46:ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let E := fun N n => defect K χ (R n) f (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
        ∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨D,hD,H,hH,hw'⟩ := derivative_rows hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ
  refine ⟨H,hH,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E hQ
  by_cases hd₂ : d = 2
  case neg =>
    simp [E,defect_eq_zero hd₂,sameDev,ustat,pairMean,Function.uncurry]
  have hc : c₁ = c₀ := by
    rcases hrow with ⟨-, -, -, -, h, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨h5', -⟩ | ⟨h6, -⟩
    · exact h
    all_goals omega
  subst d
  obtain ⟨_,_,_,_,hmean⟩ := defect_mean (C:=C) (Cp:=Cp) rfl hK2 hs hKb hr hw hf₀ ha₀ hT
    hsol hZ hχ hψ hp hh₀.1
  obtain ⟨Cg,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨W,hW,hwW⟩ := shearWeight_mass_le hw
  obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hCK := kernelBounds_nonneg hd hKb
  let J := Real.sqrt (|Cg| * W)
  let L := 4*CK*D.toReal*(J+1)*(h₀*(1+h₀))
  refine dyadic_decay_tendsto (C:=L) (p:=1) (hp.hc.trans_le hp.hc1) hp.hγ le_rfl hf₀ hsol
    (S:=fun N => kept i N₀ N c₁)
    (U:=fun N n t => sameDev (N:=N) (μ t) (E N n t)) (Eventually.of_forall fun N n hn => ?_)
  have hN := (mem_kept.mp hn).1
  have hNr := (mem_kept.mp hn).2.2.2
  have hq := hQ N n hn
  have hb := hq.hl.trans_le hq.hlb
  have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hq.hr
    hb hN hq.hR hq.hR1 hq.hh hq.hh1 hq.hr1 hq.hb1 hq.hl (cut N n) hq.path).1
  refine ⟨hNr,?_⟩
  filter_upwards [pair_ae hsol hU,hmean hN hq] with t ht' hi
  have ht := Ioo_subset_Icc_self ht'.1
  have hμ : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let S := fun z => (aAt a₀ Z t z + b N n)⁻¹
  have hS (z) : 0 ≤ S z := inv_nonneg.mpr (add_nonneg ((hG t ht).2.1.2.1 z).1 hb.le)
  have hsig : eLpNorm S 2 (μ t) ≤ ENNReal.ofReal J :=
    sigma_two (hsol.regular t ht).1.continuous.measurable (hsol.nonneg t ht)
      (fun z => (hw.1 _).le) (hG t ht).2.1 hb hW (hwW t)
  let M := D.toReal * (h n * r n ^ rho 2 e * ((b N n)⁻¹ + h n / r n))
  have hr0 : 0 < r n := hq.hr
  have hh : 0 < h n := hq.hh
  have hM : 0 ≤ M := by unfold M; positivity
  have hx (z) : (∫⁻ y, ‖velocity (U N n) t (y,z)‖ₑ ∂μ t) ≤ ENNReal.ofReal M ∧
      (∫⁻ y, ‖velocity (U N n) t (z,y)‖ₑ ∂μ t) ≤ ENNReal.ofReal (S z) * ENNReal.ofReal M := by
    unfold M
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD]
    exact hw' h₀ hh₀ hN hNr hq t ht z
  have hRK := (hKR _ hq.hR hq.hR1).continuous
  have hKmax (y) : ‖KR K χ (R n) y‖ ≤ CK*(R n)^(-alpha 2 e) :=
    (norm_KR_le hd hs hKb hχ hq.hR hq.hR1 _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hq.hR hq.hR1 (neg_le_neg hp.hα)) hCK)
  have hvar := variance (μ:=μ t) hN hRK hi.1 ht'.2 hKmax hM hS (Real.sqrt_nonneg _) hsig hx
  have hm := partnerDeriv_meas hRK (U N n) t
  have hm' : Measurable (Function.uncurry (E N n t)) := hm.sub (recenter_meas (μ:=μ t) hm)
  have hsm : Measurable (sameDev (N:=N) (μ t) (E N n t)) :=
    (measurable_const.mul (measurable_ustat hm')).sub measurable_const
  rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hsm.aestronglyMeasurable]
  refine hvar.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNr0 : (N:ℝ)^(-c₀) ≤ r n := by rw [← hc]; exact hNr
  exact variance_rate (E:=J) (D:=D.toReal) hp hN hh₀.1 hq.hr
    (hq.hr1.trans (by norm_num)) hNr0 hCK (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

#print axioms defect_sum
end KineticRiesz.Pro.MainC.Equal
