module
public import KineticRiesz.Pro.MainCEqualRaw
public import KineticRiesz.Pro.MainCEqualCorrection
public import KineticRiesz.Pro.MainCEqualSmallP
public import KineticRiesz.Pro.MainCEqualSum
public import KineticRiesz.Pro.MainCCanonAggregate
public import KineticRiesz.Pro.MainCThreeFinal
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


open KineticRiesz.Impl.LaneC.LemFieldderAux

theorem probability_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → ℝ} {A q : ℝ}
    (hq : 1 ≤ q) (hm : Measurable F) (hA : 0 ≤ A)
    (h : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal A) :
    (Integrable F μ ∧ (∫ z, |F z| ∂μ) ≤ A) ∧
    (∫⁻ z, ‖F z‖ₑ^q ∂μ) ≤ ENNReal.ofReal (A^q) := by
  have hl : (∫⁻ z, ‖F z‖ₑ ∂μ) ≤ ENNReal.ofReal A := by
    rw [← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hq)).trans h
  have hi : Integrable F μ := ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr
    (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨⟨hi,(ENNReal.ofReal_le_ofReal_iff hA).mp ((lint_abs hi).symm.trans_le hl)⟩,?_⟩
  rw [← mpow hq hm, ← ENNReal.ofReal_rpow_of_nonneg hA (by linarith)]
  exact ENNReal.rpow_le_rpow h (by linarith)

theorem correction_sum {s CK xs e a c₀ c₁ c₂ κ p ξ γ h₀ : ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)

    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hh₀ : 0 < h₀)
    (i N₀ : ℕ) (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let R := fun n => r n ^ (0.46:ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let E := fun N n => correction K f (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    ∃ A : ℕ → ℝ, Summable A ∧ (∀ n, 0 ≤ A n) ∧
    (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      Integrable (Function.uncurry (E N n t)) ((μ t).prod (μ t)) ∧
      (∫ z, |Function.uncurry (E N n t) z| ∂(μ t).prod (μ t)) ≤ A n) ∧
    (∀ N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), |∑ n ∈ kept i N₀ N c₁, scalar N (μ t) (E N n t)| ≤
      2 * ∑' n, A n) ∧
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  intro r R b l h cut U μ E hQ
  obtain ⟨q,hq,hqd,h5,h₁,h₂⟩ := small_p hd hs hp
  have hq0 : 0 < q := zero_lt_one.trans hq.1
  obtain ⟨D,_,hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hq.1.le hqd
  obtain ⟨_,F,hL,hF⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  let S := fun N => kept i N₀ N c₁
  let J := ENNReal.ofReal F + 4 * (ENNReal.ofReal D) ^ (1/q)
  have hJ : J ≠ ⊤ := by unfold J; finiteness
  let u := smallExp d e a q
  let Y := fun n => h₀ * r n ^ (u+a-1) + r n ^ u
  let A := fun n => J.toReal * (|Cp q| * h₀^(1/q) * Y n)
  have hY : Summable Y := (canon_geometric (D:=h₀) h₁).add (by
    simpa only [one_mul] using (canon_geometric (D:=1) h₂))
  have hA : Summable A := (hY.mul_left _).mul_left _
  have hY0 (n) : 0 ≤ Y n := by unfold Y r; positivity
  have hA0 (n) : 0 ≤ A n := mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (hY0 n))
  have hμ (t) (ht : t ∈ Icc (0:ℝ) T) : IsProbabilityMeasure (μ t) :=
    isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hrow (N n) (hn : n ∈ S N) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      (Integrable (Function.uncurry (E N n t)) ((μ t).prod (μ t)) ∧
       (∫ z, |Function.uncurry (E N n t) z| ∂(μ t).prod (μ t)) ≤ A n) ∧
      (∫⁻ z, ‖Function.uncurry (E N n t) z‖ₑ^q ∂(μ t).prod (μ t))
        ≤ ENNReal.ofReal ((A n)^q) := by
    obtain ⟨hN,_,_,_⟩ := mem_kept.mp hn
    have hw' := hQ N n hn
    have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr
      (hw'.hl.trans_le hw'.hlb) hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl
      (cut N n) hw'.path).1
    filter_upwards [pair_ae hsol hU] with t ht'
    have ht := Ioo_subset_Icc_self ht'.1
    have : IsProbabilityMeasure (densMeas (f t)) := hμ t ht
    have hUc : Continuous (fun z => U N n (t,z)) := hU.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    obtain ⟨hm,hc⟩ := correction_moment hq.1.le hKm (hL t ht).continuous.measurable
      hUc ht'.2 (hM t ht) (hF t ht)
    refine probability_moments hq.1.le hm (hA0 n) (hc.trans ?_)
    refine (mul_le_mul_right (hw'.Bp t ht q hq) J).trans ?_
    unfold A
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hJ,
      small_cost hw'.hr hh₀.le hq.1 h5]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (hY0 n))) _
  have hu (N n) (hn : n ∈ S N) := (hrow N n hn).mono fun _ ht => ht.1
  refine ⟨A,hA,hA0,hu,?_,?_⟩
  · intro N
    filter_upwards [(Filter.eventually_all_finset (S N)).2 (hu N)] with t ht
    by_cases hN : 2 ≤ N
    · exact scalar_sum (μ t) hN (S N) hA hA0 (fun n hn => (ht n hn).2)
    · have he : kept i N₀ N c₁ = ∅ := Finset.eq_empty_of_forall_notMem fun n hn =>
        hN (mem_kept.mp hn).1
      rw [he,Finset.sum_empty,abs_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg hA0)
  · exact integrated_sum μ T hμ S E (M := fun n => (A n)^q) hA hA0
      (fun n => Real.rpow_nonneg (hA0 n) _) hq.1 (fun N _ => hu N)
      (fun n => Eventually.of_forall fun N hn => (hrow N n hn).mono fun _ ht => ht.2)

#print axioms correction_sum
end KineticRiesz.Pro.MainC.Equal
