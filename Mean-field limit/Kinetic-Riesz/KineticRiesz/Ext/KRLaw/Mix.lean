module
public import KineticRiesz.Ext.KRLaw.Selected
public import KineticRiesz.Ext.KRLaw.Dev
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}

open KRCycles Recovery
variable {lam a b c u V W η R r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → Tuple d n → Config d (2*n)}
    {σ : ℕ → ℝ}
    {Q Q' : Tuple d n} {o : Bool}

local notation "sel" => Impl.LaneC.FailIII.pick

theorem picked_mix {μ ν : Measure (Config d (2*n))} (g : Fin k → Fin n)
    (B : Set (Config d k)) {p W : ℝ≥0∞}
    (hμ : p * ∑ a : Fin k → Fin 2, (μ.map (sel (secIdx g a))) B ≤ W)
    (hν : p * ∑ a : Fin k → Fin 2, (ν.map (sel (secIdx g a))) B ≤ W) :
    p * ∑ a : Fin k → Fin 2, ((mixLaw μ ν).map (sel (secIdx g a))) B ≤ W := by
  have he (a : Fin k → Fin 2) :
      ((mixLaw μ ν).map (sel (secIdx g a))) B = (2:ℝ≥0∞)⁻¹ *
        ((μ.map (sel (secIdx g a))) B + (ν.map (sel (secIdx g a))) B) := by
    rw [mixLaw,Measure.map_smul _ (measurable_pick _).aemeasurable,
      Measure.map_add _ _ (measurable_pick _),Measure.smul_apply,smul_eq_mul,Measure.add_apply]
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [mul_left_comm, mul_add]
  refine (mul_le_mul_right (add_le_add hμ hν) _).trans ?_
  rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]

theorem picked_eq (hs : 0 < s ∧ s < d) (hl : 0 < lam) (a : ℝ)
    (j : ℕ) (A : Set (Tuple d n)) {Z : Tuple d n → Config d (2*n)} (hm : Measurable Z) :
    mixed δ s lam (stepH a (2*n)) j A Z =
      mixLaw (((iid δ j n)[|A]).map (turnPhase false ∘ rawAt s lam a false Z))
        (((iid δ j n)[|A]).map (turnPhase true ∘ rawAt s lam a true Z)) := by
  have hh : 0 ≤ stepH a (2*n) := by unfold stepH; positivity
  have hm₁ : Measurable (exactFlowAt (odeField s lam) (-stepH a (2*n)) (stepH a (2*n))
      (-stepH a (2*n)) : Config d (2*n) → Config d (2*n)) :=
    measurable_exactFlowAt (Or.inl hs) hl hh ⟨le_rfl,neg_le_self hh⟩
  have hm₂ : Measurable (exactFlowAt (odeField s lam) (-stepH a (2*n)) (stepH a (2*n))
      (stepH a (2*n)) : Config d (2*n) → Config d (2*n)) :=
    measurable_exactFlowAt (Or.inl hs) hl hh ⟨neg_le_self hh,le_rfl⟩
  rw [mixed,endpoints,Measure.map_map hm₁ hm,
    Measure.map_map ((measurePreserving_phaseMap _).measurable.comp hm₂) hm]
  rfl

theorem p_exists (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ≥0∞, p < 1 ∧ ENNReal.ofReal (1-ε) ≤ p^k := by
  have hc : Continuous (fun x : ℝ => x^k) := by fun_prop
  have h : ∀ᶠ x in 𝓝[<] (1:ℝ), 1-ε < x^k :=
    ((hc.tendsto 1).eventually (lt_mem_nhds (by simpa using sub_lt_self (1:ℝ) hε))).filter_mono
      nhdsWithin_le_nhds
  have h₁ : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
  have h₀ : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x := (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,h1,h0⟩ := (h.and (h₁.and h₀)).exists
  refine ⟨ENNReal.ofReal x,?_,?_⟩
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 h1
  rw [← ENNReal.ofReal_pow h0.le]
  exact ENNReal.ofReal_le_ofReal hx.le

end KineticRiesz.Pro.Round
