module
public import KineticRiesz.Pro.MainCCanonRemRow
public import KineticRiesz.Pro.MainCCanonRemSingle
public import KineticRiesz.Pro.MainCCanonRemCosts

/-! Actual middle position projection estimate. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.PropGradientAux
theorem pos_mid_estimate (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e)
    {p : ℝ} (hp : p ∈ Ioo (1:ℝ) 2) (hpd : (1+s)*p < d) :
    ∃ A B' : ℝ, 0 ≤ A ∧ 0 ≤ B' ∧ ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      r < (N:ℝ)^(-c₀) →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      let μ := densMeas (f t)
      let P := posAccel K χ ψ r b h f a₀ Zf t
      eLpNorm (ustat (N:=N) (omitMid μ P)) 1 (prodLaw (f t) N) ≤
        ENNReal.ofReal (32*(N:ℝ)^(2/p-1)) * (2 * ENNReal.ofReal (A*r^(rho d e)*h^2)) +
        ENNReal.ofReal (Real.sqrt N * (B'*r^(rho d e)*h^2)) := by
  obtain ⟨D,hD,hg⟩ := dens_regSigma_pow_le hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT
  obtain ⟨B',hB',hrev⟩ := force_weight_reverse hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨F,_,hF⟩ := shearWeight_mass_le hw
  obtain ⟨E,hE,hker⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp.1.le hpd
  obtain ⟨A,hA,hpt⟩ := omitMid_posAccel_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα
  let L := (ENNReal.ofReal (4*D)*(ENNReal.ofReal F*ENNReal.ofReal E))^(1/p)
  let M := ENNReal.ofReal (2*D)*B'
  have hp0 := zero_lt_one.trans hp.1
  have hLf : L ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ 1/p) (by finiteness)).ne
  have hMf : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB'
  refine ⟨A*L.toReal,A*M.toReal, by positivity,by positivity,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hrN
  have hrow := posAccel_omit_zero hd3 hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hp hpd hN hQ hrN
  filter_upwards [ae_restrict_mem measurableSet_Icc,hrow] with t ht ht'
  intro μ P
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hpr : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hb := hQ.hl.trans_le hQ.hlb
  have hrp := hQ.hr
  have hhm := rem_pos_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrp hb hQ.hh ht
  have hm : Measurable (Function.uncurry (omitMid μ P)) :=
    (hhm.comp (mp12 μ).measurable).stronglyMeasurable.integral_prod_left'.measurable
  let a := regSigma b (aAt a₀ Zf t)
  have ha (x) : 0 ≤ a x :=
    inv_nonneg.mpr (add_nonneg (show 0 ≤ aAt a₀ Zf t x from (ha₀.2.1 _).1) hb.le)
  have h0 (x) : f t x ≤ D * shearWeight w t x := by
    simpa only [pow_zero,mul_one] using hg t ht b hb 0 (by decide) x
  have h1 (x) : f t x * a x ≤ D * shearWeight w t x := by
    simpa only [pow_one] using hg t ht b hb 1 (by decide) x
  have hm' := weighted_mid_cost (g:=f t) (K:=K) (V:=omitMid μ P) (w:=shearWeight w t) (a:=a)
    (E:=ENNReal.ofReal E) ENNReal.ofReal_ne_top hp.1 hp.2.le
    (by positivity : 0 ≤ A*r^(rho d e)*h^2) hD
    (hsol.regular t ht).1.continuous.measurable (hsol.nonneg t ht) (fun x => (hw.1 _).le)
    ha h0 h1 (hg t ht b hb 2 le_rfl) (hF t) (hker t ht) (hrev t ht) hm
    (hpt r ⟨hrp,hQ.hr1⟩ b ⟨hb,hQ.hb1⟩ h hQ.hh t ht)
  refine one_mean_pair (μ:=μ) (G:=omitMid μ P) hN hm ht' hp.1.le hp.2.le
    (by positivity) ENNReal.ofReal_ne_top ?_ ?_
  · refine hm'.1.trans_eq ?_
    rw [show A*L.toReal*r^(rho d e)*h^2 = A*r^(rho d e)*h^2*L.toReal by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ A*r^(rho d e)*h^2),ENNReal.ofReal_toReal hLf]
  · intro y
    rw [show A*M.toReal*r^(rho d e)*h^2 = A*r^(rho d e)*h^2*M.toReal by ring]
    have hx := hm'.2 y
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hMf]; exact hx)

#print axioms pos_mid_estimate
end KineticRiesz.Pro.MainC
