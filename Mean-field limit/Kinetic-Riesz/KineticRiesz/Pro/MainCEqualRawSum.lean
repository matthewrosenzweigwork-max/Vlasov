module
public import KineticRiesz.Pro.MainCEqualRaw
public import KineticRiesz.Pro.MainCEqualWeighted
public import KineticRiesz.Pro.MainCEqualSum
public import KineticRiesz.Pro.MainCCanonAggregate
public import KineticRiesz.Pro.MainCFixedG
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

/- The first term of line 1562, with both orderings. Use a common short
window for the two applications of weighted_power. -/
theorem raw_sum {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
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
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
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
    let E := fun N n => raw K χ (R n) (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →
    (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ t ∈ Icc (0:ℝ) T,
      Integrable (Function.uncurry (E N n t)) ((μ t).prod (μ t)) ∧
      (∫ z, |Function.uncurry (E N n t) z| ∂(μ t).prod (μ t)) ≤ D * r n ^ δ) ∧
    (∀ N, ∀ t ∈ Icc (0:ℝ) T, |∑ n ∈ kept i N₀ N c₁, scalar N (μ t) (E N n t)| ≤
      2 * ∑' n, D * r n ^ δ) ∧
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,q,hq,hgq,hqd,hg⟩ := same_margin hd hs hp
  have hα : 0 ≤ alpha d e := by linarith [hp.hα]
  have had : alpha d e < d := (le_mul_of_one_le_right hα hq.1.le).trans_lt hqd
  obtain ⟨D,hD,H,hH,h1⟩ := weighted_power hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hrow hp hκ (q:=1) le_rfl (by simpa using hg) (by simpa using had)
  obtain ⟨D',hD',H',hH',h2⟩ := weighted_power hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hrow hp hκ hq.1.le hgq hqd
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  refine ⟨D.toReal,δ,ENNReal.toReal_nonneg,hδ,min H H',lt_min hH hH',?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E hQ
  let S := fun N => kept i N₀ N c₁
  let A := fun n => D.toReal * r n ^ δ
  let L := fun n b => ENNReal.ofReal (BpCost d e (r n) b (h n) p Cp)
  let M := fun n b => D' * ENNReal.ofReal (r n ^ δ) + L n b ^ p
  have hμ (t) (ht : t ∈ Icc (0:ℝ) T) : IsProbabilityMeasure (μ t) :=
    isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hA : Summable A := canon_geometric hδ
  have hA0 (n) : 0 ≤ A n := by unfold A r; positivity
  have hrn (n) : 0 < r n := by unfold r; positivity
  have hrow' (N n) (hn : n ∈ S N) (t) (ht : t ∈ Icc (0:ℝ) T) :
      (Integrable (Function.uncurry (E N n t)) ((μ t).prod (μ t)) ∧
       (∫ z, |Function.uncurry (E N n t) z| ∂(μ t).prod (μ t)) ≤ A n) ∧
      (∫⁻ z, ‖Function.uncurry (E N n t) z‖ₑ^(q*(p/(p+q-1))) ∂(μ t).prod (μ t))
        ≤ M n (b N n) := by
    have := hμ t ht
    obtain ⟨hN,_,_,hNr⟩ := mem_kept.mp hn
    have hw' := hQ N n hn
    have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr
      (hw'.hl.trans_le hw'.hlb) hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl
      (cut N n) hw'.path).1
    have hUc : Continuous (fun z => U N n (t,z)) := hU.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    have ha := h1 h₀ ⟨hh₀.1,hh₀.2.trans (min_le_left _ _)⟩ hN hNr hw' t ht
    simp only [ENNReal.rpow_one] at ha
    have hb := h2 h₀ ⟨hh₀.1,hh₀.2.trans (min_le_right _ _)⟩ hN hNr hw' t ht
    obtain ⟨hi,hx,hy⟩ := raw_bounds hp.hp.1 hq.1 (μ t) hKm
      (hKR (R n) hw'.hR hw'.hR1).continuous.measurable hUc
      (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) ha hb (hw'.Bp t ht p hp.hp)
    refine ⟨⟨hi,?_⟩,hy⟩
    apply (ENNReal.ofReal_le_ofReal_iff (hA0 n)).mp
    rw [← lint_abs hi, show A n = D.toReal * r n ^ δ from rfl, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hD]
    exact hx
  have hu (N n) (hn : n ∈ S N) (t) (ht : t ∈ Icc (0:ℝ) T) := (hrow' N n hn t ht).1
  refine ⟨hu,?_,?_⟩
  · intro N t ht
    by_cases hN : 2 ≤ N
    · exact scalar_sum (μ t) hN (S N) hA hA0 (fun n hn => (hu N n hn t ht).2)
    · have he : kept i N₀ N c₁ = ∅ := Finset.eq_empty_of_forall_notMem fun n hn =>
        hN (mem_kept.mp hn).1
      rw [he,Finset.sum_empty,abs_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg hA0)
  · refine integrated_sum μ T hμ S E (M := fun n => (M n (r n ^ beta e)).toReal)
      hA hA0 (fun _ => ENNReal.toReal_nonneg) (interpolate_gt_one hp.hp.1 hq.1)
      (fun N _ n hn => (ae_restrict_mem measurableSet_Icc).mono fun t ht => hu N n hn t ht) ?_
    intro n
    filter_upwards [bb_eventually (d:=d) e κ (hrn n)] with N hN
    intro hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have he : M n (r n ^ beta e) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hD' ENNReal.ofReal_ne_top,
       ENNReal.rpow_ne_top_of_nonneg (by linarith [hp.hp.1]) ENNReal.ofReal_ne_top⟩
    rw [ENNReal.ofReal_toReal he,← hN]
    exact (hrow' N n hn t ht).2

#print axioms raw_sum
end KineticRiesz.Pro.MainC.Equal
