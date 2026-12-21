module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillDomination
public import KineticRiesz.Impl.LaneH.GibbsUltra.PotBound

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH InformationTheory
open scoped ENNReal

noncomputable def positionEnergy {d N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (X : Fin N → Pos d) : ℝ :=
  (1 / (N : ℝ)) * (∑ i, ∑ j, if i < j then rieszPotential s (X i - X j) else 0)
    - ∑ i, potP s f₀ (X i) + (N : ℝ) * potI s f₀ / 2

theorem measurable_positionEnergy {d N : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} (hp : Measurable (potP s f₀)) :
    Measurable (positionEnergy (N := N) s f₀) := by
  have hV := KineticRiesz.Impl.LaneF.restore_measurable_rieszPotential (d := d) s
  have hv : ∀ i j : Fin N, Measurable
      (fun X : Fin N → Pos d => if i < j then rieszPotential s (X i - X j) else 0) := by
    intro i j
    split_ifs
    · exact hV.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
    · exact measurable_const
  unfold positionEnergy
  exact (((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hv i j).const_mul _).sub
    (Finset.measurable_sum _ fun i _ => hp.comp (measurable_pi_apply i))).add measurable_const

/-- The exact modulated-energy expectation is identical under the original
law and its velocity-rounded fill. -/
theorem modEnergy_integral_eq_fill_roundV {d N : ℕ} {s : ℝ} {f₀ : Phase d → ℝ}
    (hp : Measurable (potP s f₀)) (P Q : Measure (Config d N))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (I : Finset (Fin d)) (u : ℝ)
    (ha : Q.map (fun Z i => roundV I u (Z i)) ≪ P.map (fun Z i => roundV I u (Z i))) :
    ∫ Z, modEnergy (N := N) s f₀ Z ∂(fillLaw P (fun Z i => roundV I u (Z i)) Q) =
      ∫ Z, modEnergy (N := N) s f₀ Z ∂Q := by
  let A : Config d N → (Fin N → Pos d) := fun Z i => (Z i).1
  let Ξ := positionEnergy (N := N) s f₀
  have hΞ : Measurable Ξ := measurable_positionEnergy hp
  have hA : Measurable A := Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hm : (fillLaw P (fun Z i => roundV I u (Z i)) Q).map A = Q.map A :=
    map_positions_eq_fill_roundV I u ha
  have hEq : (fun Z : Config d N => modEnergy s f₀ Z) = fun Z => Ξ (A Z) := rfl
  rw [hEq, ← integral_map hA.aemeasurable hΞ.aestronglyMeasurable, hm,
    integral_map hA.aemeasurable hΞ.aestronglyMeasurable]

/-- The velocity half of the observed Gibbs clause for the same round laws,
using their original modulated energy. No new microscopic convergence premise. -/
theorem observed_roundV_gibbs {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfm : Measurable f₀)
    (hM : ∀ x, spatialDensity f₀ x ≤ M) (hW : ModEnergyWellDefined s f₀)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hsym : ∀ N, IsSymmetric (Q N)) (hinit : InitCond f₀ Q) (hen : EnergyCond s f₀ Q)
    (hbounded : ∀ᶠ N in atTop, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ Q N ≤ c • prodLaw f₀ N)
    (I : Finset (Fin d)) (u : ℕ → ℝ)
    (hobs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      observedEntropy (roundV I (u N)) (Q N) f₀ ≤ ENNReal.ofReal (ε * N))
    (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      observedGibbsEntropy s (roundV I (u N)) (Q N) f₀ β ≤ ENNReal.ofReal (ε * N) := by
  have hD := fun N => measurable_roundV I (u N)
  obtain ⟨hm,_,_,_⟩ := potP_data hs hsd hf hfm hM
  have := KineticRiesz.Impl.LaneF.restore_densMeas_isProb hf
  have hP (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) := by unfold prodLaw; infer_instance
  obtain ⟨⟨hK, -, -⟩, -, hlim⟩ := hen
  refine observedGibbs_eventually hs hsd hf hfm hM hW (fun N => roundV I (u N)) hD Q hobs ?_ ?_ B
  · filter_upwards [hbounded,eventually_ge_atTop (1 : ℕ)] with N hN h
    obtain ⟨c,hc,hle⟩ := hN
    exact fillLaw_modEnergy_integrable hs hf hW h (hD N) hle hc
  · intro ε hε
    have hto : Tendsto (fun N =>
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N)).toReal) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      rw [ENNReal.toReal_zero] at h
      exact h
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
      hto.eventually (eventually_le_nhds hε),hobs 1 zero_lt_one,eventually_ge_atTop (1 : ℕ)] with N h1 h2 hobsN hN
    let T : Config d N → Config d N := fun Z i => roundV I (u N) (Z i)
    have hT : Measurable T := Measurable.of_eval fun i => (hD N).comp (measurable_pi_apply i)
    have hpi : (prodLaw f₀ N).map T = Measure.pi fun _ : Fin N => (densMeas f₀).map (roundV I (u N)) := by
      unfold prodLaw T
      exact Measure.pi_map_pi (fun _ => (hD N).aemeasurable)
    have hac : (Q N).map T ≪ (prodLaw f₀ N).map T := by
      have hfin : observedEntropy (roundV I (u N)) (Q N) f₀ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hobsN
      unfold observedEntropy at hfin
      rw [← hpi] at hfin
      exact (klDiv_ne_top_iff.mp hfin).1
    have he := modEnergy_integral_eq_fill_roundV hm (prodLaw f₀ N) (Q N) I (u N) hac
    rw [he]
    have hmap : ∀ i, (Q N).map (fun Z => Z i) = densMeas f₀ := by
      obtain ⟨n,rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
      exact map_eval_of_symm hf (hsym _) (hinit.1 n)
    exact (mean_modEnergy_bound hs hf hfm hW hK hN (Q N) hmap (ne_top_of_lt h1)).2.trans h2

end KineticRiesz.Impl.LaneH.GibbsUltra
