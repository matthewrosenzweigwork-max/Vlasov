module

public import KineticRiesz.Impl.LaneC.FailIII.MemberAgg
public import KineticRiesz.Impl.LaneC.FailIII.BranchPair
public import KineticRiesz.Impl.LaneG.FailEntLower

/-!
# th:failure (iii), node Fiii5 (5e): generic one-selection summation

* `lintegral_phaseMap_preimage`: change of variables `x = phaseMap L y` (an involution) on `Config d k`;
* `sum_branch_le_gen`: sum over the member choices `a` of the `θ`-level branch bound, transferred to the parameter space
  `(Q, μ)` along `G` (`pushLE`), identified there a.e. with an explicit jointly measurable kernel (`ae_pi_forall`) and aggregated
  with `agg_sum`;
* `sum_cast`: reindexing of the member choices along `m = m'`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

theorem phaseMap_phaseMap {k : ℕ} (L : Pos d ≃ₗᵢ[ℝ] Pos d) (hL : ∀ x, L (L x) = x) (Z : Config d k) :
    phaseMap L (phaseMap L Z) = Z := by
  funext i; simp [phaseMap, hL]

theorem measurableEmbedding_phaseMap {k : ℕ} (L : Pos d ≃ₗᵢ[ℝ] Pos d) (hL : ∀ x, L (L x) = x) :
    MeasurableEmbedding (phaseMap (N := k) L) :=
  (MeasurableEquiv.mk ⟨phaseMap L, phaseMap L, phaseMap_phaseMap L hL, phaseMap_phaseMap L hL⟩
    (measurePreserving_phaseMap L).measurable (measurePreserving_phaseMap L).measurable).measurableEmbedding

theorem lintegral_phaseMap_preimage {k : ℕ} (L : Pos d ≃ₗᵢ[ℝ] Pos d) (hL : ∀ x, L (L x) = x)
    (H : Config d k → ℝ≥0∞) (B : Set (Config d k)) :
    ∫⁻ y in phaseMap L ⁻¹' B, H y = ∫⁻ x in B, H (phaseMap L x) := by
  have := (measurePreserving_phaseMap (N := k) L).setLIntegral_comp_preimage_emb
    (measurableEmbedding_phaseMap L hL) (fun x => H (phaseMap L x)) B
  simpa only [phaseMap_phaseMap L hL] using this

theorem measurableSet_phaseMap_preimage {k : ℕ} (L : Pos d ≃ₗᵢ[ℝ] Pos d) {B : Set (Config d k)}
    (hB : MeasurableSet B) : MeasurableSet (phaseMap L ⁻¹' B) :=
  (measurePreserving_phaseMap L).measurable hB

theorem sum_cast {M N k : ℕ} (hm : M = N) (F : (Fin k → Fin M) → ℝ≥0∞) :
    ∑ a : Fin k → Fin M, F a = ∑ a : Fin k → Fin N, F (fun l => Fin.cast hm.symm (a l)) := by
  subst hm
  simp

/-- One selection, all member choices: the `θ`-level branch bound summed over `a`, in terms of the parameter law. -/
theorem sum_branch_le_gen {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q] (μ : Measure Q)
    [IsProbabilityMeasure μ] {G : Q → Θ} (hG : AEMeasurable G μ) (k m : ℕ) {C₁ C₂ : ℝ≥0∞}
    (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞) (Ξ : Fin m → Θ → Phase d → ℝ≥0∞) (Φ : Fin m → Q → Phase d → ℝ≥0∞)
    (hΦ : ∀ b, Measurable (Function.uncurry (Φ b)))
    (hae : ∀ᵐ q ∂μ, ∀ b y, Ξ b (G q) y = Φ b q y) (c : Phase d → ℝ≥0∞) (hc : Measurable c) (M : ℝ≥0∞)
    (hcM : ∀ y, ∑ b, ∫⁻ q, Φ b q y ∂μ = M * c y) {T : Set (Config d k)} (hT : MeasurableSet T) :
    ∑ a : Fin k → Fin m, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in T, ∏ l, Ξ (a l) (θs l) (y l)
        ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G) ≤
      C₁ * (C₂ * (M ^ k * ∫⁻ y in T, ∏ l, c (y l) ∂(volume : Measure (Config d k)))) := by
  have hvol : (volume : Measure (Config d k)) = Measure.pi fun _ : Fin k => (volume : Measure (Phase d)) :=
    volume_pi
  have hqs := ae_pi_forall (ι := Fin k) μ hae
  have h1 : ∀ a : Fin k → Fin m, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in T, ∏ l, Ξ (a l) (θs l) (y l)
        ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G) ≤
      C₁ * (C₂ * ∫⁻ qs, ∫⁻ y in T, ∏ l, Φ (a l) (qs l) (y l)
        ∂(volume : Measure (Config d k)) ∂(Measure.pi fun _ : Fin k => μ)) := by
    intro a
    refine (pushLE hG k (fun θs => C₁ * (C₂ * ∫⁻ y in T, ∏ l, Ξ (a l) (θs l) (y l)
      ∂(volume : Measure (Config d k))))).trans ?_
    have h2 : ∫⁻ qs, C₁ * (C₂ * ∫⁻ y in T, ∏ l, Ξ (a l) (G (qs l)) (y l)
        ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ) =
        ∫⁻ qs, C₁ * (C₂ * ∫⁻ y in T, ∏ l, Φ (a l) (qs l) (y l)
          ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hqs] with qs hq
      congr 3
      funext y
      exact Finset.prod_congr rfl fun l _ => hq l (a l) (y l)
    rw [h2, lintegral_const_mul' _ _ hC₁, lintegral_const_mul' _ _ hC₂]
  calc ∑ a : Fin k → Fin m, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in T, ∏ l, Ξ (a l) (θs l) (y l)
        ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)
      ≤ ∑ a : Fin k → Fin m, C₁ * (C₂ * ∫⁻ qs, ∫⁻ y in T, ∏ l, Φ (a l) (qs l) (y l)
        ∂(volume : Measure (Config d k)) ∂(Measure.pi fun _ : Fin k => μ)) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = C₁ * (C₂ * (M ^ k * ∫⁻ y in T, ∏ l, c (y l) ∂(volume : Measure (Config d k)))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        rw [hvol]
        exact agg_sum μ (volume : Measure (Phase d)) k m Φ hΦ c hc M hcM hT

end KineticRiesz.Impl.LaneC.FailIII
