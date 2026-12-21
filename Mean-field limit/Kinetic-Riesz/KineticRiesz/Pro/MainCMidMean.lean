module
public import KineticRiesz.Pro.MainCEqualActual

/-! The full scalar centering is negligible on the moving middle
interval. This is a tail estimate for the summable envelope in
Equal.principal_sum. Dimension two has no middle interval. -/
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


theorem moving_envelope {i N₀ : ℕ} {c₀ c₁ : ℝ} {W : ℕ → ℝ}
    {η : ℕ → ℕ → ℝ → ℝ}
    (hc : 0 < c₀) (hW : Summable W) (hW0 : ∀ n, 0 ≤ W n)
    (hη : ∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      |η N n t| ≤ W n) :
    ∃ B : ℕ → ℝ≥0∞, Tendsto B atTop (𝓝 0) ∧ ∀ N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀, ‖η N n t‖ₑ ≤ B N := by
  let A := fun (N n : ℕ) => if (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) then W n else 0
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-c₀)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hA0 (N n : ℕ) : 0 ≤ A N n := by unfold A; split <;> [exact hW0 n; exact le_rfl]
  have hA (N n : ℕ) : A N n ≤ W n := by unfold A; split <;> [exact le_rfl; exact hW0 n]
  have ha (n : ℕ) : Tendsto (fun N => A N n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds
      (show (0:ℝ) < 2^(-(n:ℝ)) by positivity))] with N hN
    exact (ite_eq_right (not_lt.mpr hN.le)).symm
  have hsum := tendsto_tsum_of_dominated_convergence (f := A) (g := fun _ => (0:ℝ)) hW
    ha (Eventually.of_forall fun N n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hA0 N n)]; exact hA N n)
  refine ⟨fun N => ENNReal.ofReal (∑' n, A N n),by simpa using ENNReal.tendsto_ofReal hsum, ?_⟩
  intro N
  have hs := Summable.of_nonneg_of_le (hA0 N) (hA N) hW
  filter_upwards [(Filter.eventually_all_finset (kept i N₀ N c₁)).2 (hη N)] with t ht
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (hs.sum_le_tsum (kept i N₀ N c₁ \ kept i N₀ N c₀) fun n _ => hA0 N n))
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hA0 N n)]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn₁,hn₀⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hN,hN₀,hni,_⟩ := mem_kept.mp hn₁
  have hl : (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) :=
    lt_of_not_ge fun he => hn₀ (mem_kept.mpr ⟨hN,hN₀,hni,he⟩)
  unfold A
  rw [ite_eq_left hl,← ofReal_norm_eq_enorm,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (ht n hn₁)

theorem mid_mean_bound {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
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
    let E := fun N n => principal K χ (R n) f (U N n)
    let Df := fun N n => defect K χ (R n) f (U N n)
    let η := fun N n t => scalar N (μ t) (E N n t) + scalar N (μ t) (Df N n t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    ∃ B : ℕ → ℝ≥0∞, Tendsto B atTop (𝓝 0) ∧ ∀ N, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀, ‖η N n t‖ₑ ≤ B N := by
  by_cases hd₂ : d = 2
  · have he : c₁ = c₀ := by
      rcases hrow with ⟨_,_,_,_,h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,_,_,_,h,_⟩ <;> first | exact h | omega
    refine ⟨1,one_pos,?_⟩
    intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E Df η hQ
    exact ⟨fun _ => 0,tendsto_const_nhds,fun N => Eventually.of_forall fun t => by simp [he]⟩
  obtain ⟨D,δ,hD,hδ,H,hH,hx⟩ :=
    raw_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ
  refine ⟨H,hH,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E Df η hQ
  obtain ⟨hX,_,_⟩ := hx h₀ hh₀ i N₀ C Cp Q hQ
  obtain ⟨A,hA,hA0,hY,_,_⟩ := correction_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT
    hsol hZ hχ hψ hp hh₀.1 i N₀ C Cp Q hQ
  let X := fun N n => raw K χ (R n) (U N n)
  let Y := fun N n => correction K f (U N n)
  let S := fun N => kept i N₀ N c₁
  let W := fun n => 2 * (D * r n ^ δ) + 2 * A n
  have hW : Summable W :=
    ((canon_geometric (D := D) hδ).mul_left 2).add (hA.mul_left 2)
  have hW0 (n) : 0 ≤ W n := by
    have := hA0 n
    unfold W r
    positivity
  have he (N n) (hn : n ∈ S N) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), Function.uncurry (E N n t) =ᵐ[(μ t).prod (μ t)]
        Function.uncurry (fun x y => X N n t x y - Y N n t x y) := by
    filter_upwards [decompose hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      (mem_kept.mp hn).1 (hQ N n hn)] with t ht
    filter_upwards [ht] with z hz
    change equalKernel K χ (R n) f (U N n) t z.1 z.2 - defect K χ (R n) f (U N n) t z.1 z.2 = _
    exact (congrArg (· - defect K χ (R n) f (U N n) t z.1 z.2) hz).trans (add_sub_cancel_right _ _)
  have hb (N n) (hn : n ∈ S N) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), |scalar N (μ t) (E N n t)| ≤ W n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,he N n hn,hY N n hn] with t ht he' hy
    have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hx := hX N n hn t ht
    have hN := (mem_kept.mp hn).1
    rw [(sub_ae N (μ t) hx.1 hy.1 he').1]
    exact (abs_sub _ _).trans (add_le_add (scalar_bound _ hN hx.2) (scalar_bound _ hN hy.2))
  refine moving_envelope hp.hc hW hW0 ?_
  intro N n hn
  filter_upwards [hb N n hn] with t ht
  have hzero : scalar N (μ t) (Df N n t) = 0 := by
    simp [Df,defect_eq_zero hd₂,scalar,pairMean,Function.uncurry]
  change |scalar N (μ t) (E N n t) + scalar N (μ t) (Df N n t)| ≤ _
  rw [hzero,add_zero]
  exact ht

theorem mid_mean_sum {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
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
    let E := fun N n => principal K χ (R n) f (U N n)
    let Df := fun N n => defect K χ (R n) f (U N n)
    let η := fun N n t => scalar N (μ t) (E N n t) + scalar N (μ t) (Df N n t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ _z, ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀,
      ‖η N n t‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨H,hH,h⟩ := mid_mean_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ
  refine ⟨H,hH,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h' cut U μ E Df η hQ
  obtain ⟨B,hB,hη⟩ := h h₀ hh₀ i N₀ C Cp Q hQ
  have ht := ENNReal.Tendsto.mul_const hB (Or.inr (ENNReal.ofReal_ne_top (r := (T:ℝ))))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun N => ?_)
  have hvol : ENNReal.ofReal (T:ℝ) = volume (Icc (0:ℝ) T) := by rw [Real.volume_Icc,sub_zero]
  rw [hvol,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,hη N] with t ht hη'
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  rw [lintegral_const,measure_univ,mul_one]
  exact hη'

#print axioms moving_envelope
#print axioms mid_mean_bound
#print axioms mid_mean_sum
end KineticRiesz.Pro.MainC.Equal
