module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillPairBounds
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillInitial
public import KineticRiesz.Ext.KRRec.Fixed
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory ProbabilityTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII InformationTheory
open scoped ENNReal
variable {d n : ℕ}
variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

theorem injective_finTwo_iff {α : Type*} (f : Fin 2 → α) :
    Function.Injective f ↔ f 0 ≠ f 1 := by
  constructor
  · intro h e
    exact (by decide : (0 : Fin 2) ≠ 1) (h e)
  · intro h i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h e)
    · exact False.elim (h e.symm)
    · rfl

/-- The bounded good part comes from distinct source packets, and the bad
part is the actual weighted partner term of the same physical law. -/
theorem setup_fill_round_split (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hg : GoodDom (failF D s) (fun j n => mixed D s lam (stepH a (2*n)) j
      (event D j a b c u (E j) V W₀ n) (Y j n)))
    {A : ℝ} (hA : 0 < A) (I : Finset (Fin d)) (q : ℕ → ℝ) :
    let F := pushDens (phaseScale d hA.ne' hA.ne') (failF D s)
    let H := fun j n => fillLaw (prodLaw F (2*n)) (fun Z i => roundX I (q n) (Z i))
      ((raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A))
    ∃ pmin : ℝ, 0 < pmin ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ hn : 2 ≤ 2*n,
      IsProbabilityMeasure (H j n) ∧
      ∃ G J : Measure (Config d 2),
        margLE 2 hn (H j n) = G+J ∧ G ≤ (2:ℝ≥0∞) • prodLaw F 2 ∧
        (∫⁻ Z, ENNReal.ofReal (rieszPotential s ((Z 0).1-(Z 1).1)) ∂J) ≤
          (↑(2*n-1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((A*(3*pmin*stepH a (2*n)/8))^(-s)/s) := by
  intro F H
  classical
  obtain ⟨pmin,hpm,hAx⟩ := setup_axial_mixed T
  have hfc := isCcProbDensity_failF T.H.hd T.hD
  have hF := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ hA hfc)
  let M := fun j n => mixed D s lam (stepH a (2*n)) j
    (event D j a b c u (E j) V W₀ n) (Y j n)
  have hg' := hg 2 (by decide) (1/2) (by norm_num)
  refine ⟨pmin,hpm,?_⟩
  filter_upwards [hg',hAx,T.mixed_prob,T.mixed_KL] with j hgj hAxj hpj hKj
  filter_upwards [hgj,hAxj,hpj,hKj] with n hgN hAxN hpN hKN
  intro hn
  have hn' : 0 < n := by omega
  have : IsProbabilityMeasure (M j n) := hpN
  have := LaneE.prodLaw_isProbabilityMeasure (isProbDensity_of_isCcProbDensity hfc) (2*n)
  have hMc : M j n ≪ prodLaw (failF D s) (2*n) :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKN)).1
  let B := (allPerms (2*n)).filter (fun σ => grpIdx (m := 2) (σ (Fin.castLE hn 0)) ≠
    grpIdx (m := 2) (σ (Fin.castLE hn 1)))
  let G₀ := (↑B.card : ℝ≥0∞)⁻¹ •
    ∑ σ ∈ B, (M j n).map (fun Z i => Z (σ (Fin.castLE hn i)))
  have hb : (2:ℝ≥0∞)⁻¹ • G₀ ≤ prodLaw (failF D s) 2 := by
    have hh := hgN hn
    simp only [injective_finTwo_iff] at hh
    rw [show ENNReal.ofReal (1-1/2:ℝ) = (2:ℝ≥0∞)⁻¹ by
      rw [show (1-1/2:ℝ)=2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num] at hh
    exact hh
  have hb' : G₀ ≤ (2:ℝ≥0∞) • prodLaw (failF D s) 2 := by
    have hh : (2:ℝ≥0∞) • ((2:ℝ≥0∞)⁻¹ • G₀) ≤ (2:ℝ≥0∞) • prodLaw (failF D s) 2 := by
      gcongr
    rwa [smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul] at hh
  let ρ := 3*pmin*stepH a (2*n)/8
  have hρ : 0 < ρ := by unfold ρ stepH; positivity
  obtain ⟨G,J,hG,hDom,hJ⟩ := filled_pair_split T.H.hd T.H.hs hA hρ hfc (M j n) hMc hn'
    I (q n) hAxN hb'
  have hscale : (symmLaw (M j n)).map (scaleMap A A) = symmLaw ((M j n).map (scaleMap A A)) := by
    unfold symmLaw
    rw [Measure.map_smul _ (measurable_scaleMap A A).aemeasurable,
      Measure.map_finset_sum (hf := (measurable_scaleMap A A).aemeasurable)]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    have hperm : Measurable (fun Z : Config d (2*n) => Z ∘ σ) :=
      Measurable.of_eval fun i => measurable_pi_apply (σ i)
    rw [Measure.map_map (measurable_scaleMap A A) hperm,
      Measure.map_map hperm (measurable_scaleMap A A)]
    rfl
  have hraw : raw D s lam a b c u E V W₀ Y j n = symmLaw (M j n) := rfl
  have hS : (raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A) ≪ prodLaw F (2*n) := by
    have hh := ((symmLaw_ac_prod (isProbDensity_of_isCcProbDensity hfc) hMc).map (measurable_scaleMap A A))
    rw [prodLaw_map_scaleMap hfc.1.continuous.measurable _ hA.ne' hA.ne'] at hh
    exact hh
  have hRawProb : IsProbabilityMeasure (raw D s lam a b c u E V W₀ Y j n) :=
    isProbabilityMeasure_symmLaw (M j n)
  have : IsProbabilityMeasure ((raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap A A).aemeasurable).mpr hRawProb
  have hT : Measurable (fun (Z : Config d (2*n)) i => roundX I (q n) (Z i)) :=
    Measurable.of_eval fun i => (measurable_roundX I _).comp (measurable_pi_apply i)
  have : IsProbabilityMeasure (prodLaw F (2*n)) := LaneE.prodLaw_isProbabilityMeasure hF _
  have hFill : IsProbabilityMeasure (H j n) :=
    isProbabilityMeasure_fillLaw hT (hS.map hT)
  refine ⟨hFill,G,J,?_,hDom,hJ⟩
  simpa only [H,hraw,hscale] using hG

end KineticRiesz.Impl.LaneH.GibbsUltra
