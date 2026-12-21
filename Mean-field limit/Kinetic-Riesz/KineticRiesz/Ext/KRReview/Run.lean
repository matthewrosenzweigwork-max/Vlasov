module
public import KineticRiesz.Ext.KRReview.Endpoint

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}


@[expose] def NearData (h c L : ℝ) (M : ℝ≥0∞) (P : Measure (Config d (2*n))) : Prop :=
  ∃ (μ : Measure (Fin n → Param d)) (ρ : Measure (Param d))
      (F G : (Fin n → Param d) → Config d (2*n)) (B : ℝ),
    P = symmLaw (mixLaw (μ.map F) (μ.map G)) ∧
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ρ ∧ AEMeasurable F μ ∧ AEMeasurable G μ ∧
    0 < B ∧
    (∀ i l : Fin n, i ≠ l → μ.map (fun ω => (ω i,ω l)) ≤ (4 : ℝ≥0∞) • ρ.prod ρ) ∧
    (∀ t, ∀ b : Fin 2, ρ.map (fun q => broken h q b t) ≤ M • volume) ∧
    (∀ᵐ ω ∂μ, EndpointClose h (-h) c B L ω (F ω)) ∧
    (∀ᵐ ω ∂μ, EndpointClose h h c B L ω (G ω))

theorem nearData_prob_symm {h c L : ℝ} {M : ℝ≥0∞} {P : Measure (Config d (2*n))}
    (hD : NearData h c L M P) : IsProbabilityMeasure P ∧ IsSymmetric P := by
  obtain ⟨μ,ρ,F,G,B,rfl,hμ,-⟩ := hD
  have : IsProbabilityMeasure (mixLaw (μ.map F) (μ.map G)) := by
    constructor
    rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  exact ⟨isProbabilityMeasure_symmLaw _, isSymmetric_symmLaw _⟩

theorem nearData_bound {s r L R c h C : ℝ} {M : ℝ≥0∞}
    (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hrL : r ≤ L) (hRL : R ≤ L)
    (hc : 0 < c) (hh : 0 < h)
    {P : Measure (Config d (2*n))} (hD : NearData h c R M P)
    (hC : 0 ≤ C) (hcross : 4 * M * (∫⁻ x : Pos d, ENNReal.ofReal (crossCost s r x)) ≤ ENNReal.ofReal C) :
    ∫⁻ Z, nearMean s r L Z ∂P ≤ ENNReal.ofReal (((((2*n:ℕ):ℝ)^2)⁻¹) *
      (2^2 * (n * |gRad s (c*h)| + (n:ℝ)^2 * C))) := by
  obtain ⟨μ,ρ,F,G,B,rfl,hμ,hρ,hF,hG,hB,hd,hb,he,hf⟩ := hD
  refine near_both s r L
    (near_one hs hr hr1 hrL hB hc hh hd (hb (-h)) hF ?_ hC hcross)
    (near_one hs hr hr1 hrL hB hc hh hd (hb h) hG ?_ hC hcross)
  · filter_upwards [he] with ω ho
    exact ⟨ho.within, ho.sep, ho.cross, fun i l => (ho.diam i l).trans hRL⟩
  · filter_upwards [hf] with ω ho
    exact ⟨ho.within, ho.sep, ho.cross, fun i l => (ho.diam i l).trans hRL⟩

theorem nearData_small {s R a c ε : ℝ} {M : ℝ≥0∞}
    (hs : 0 < s) (ha : s*a < 1) (hc : 0 < c)
    {P : (n : ℕ) → Measure (Config d (2*n))}
    (hD : ∀ᶠ n in atTop, NearData (stepH a (2*n)) c R M (P n))
    (hε : 0 < ε) {r L : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrL : r ≤ L) (hRL : R ≤ L)
    (hcross : 4 * M * (∫⁻ x : Pos d, ENNReal.ofReal (crossCost s r x)) ≤ ENNReal.ofReal (ε/2)) :
    ∀ᶠ n in atTop, ∫⁻ Z, nearMean s r L Z ∂(P n) ≤ ENNReal.ofReal ε := by
  have hg : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id
  have hi := (tendsto_inv_mul_gRad_stepH hs.le hc ha).comp hg
  filter_upwards [hD,hi.eventually (ge_mem_nhds (by positivity : 0 < ε/4)),
    eventually_ge_atTop 1] with n hd hi hn
  have h2 : 0 < 2*n := by omega
  refine (nearData_bound hs hr hr1 hrL hRL hc (stepH_pos h2) hd (by positivity)
    hcross).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = 2 * ((((2*n:ℕ):ℝ))⁻¹ * |gRad s (c * stepH a (2*n))|) + ε/2 := by
      push_cast
      field_simp
    _ ≤ ε := by simp only [Function.comp_apply] at hi; linarith

end KineticRiesz.Pro.Round

