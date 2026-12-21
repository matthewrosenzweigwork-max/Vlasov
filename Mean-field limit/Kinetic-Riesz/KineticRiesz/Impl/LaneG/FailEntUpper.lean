module

public import KineticRiesz.Impl.LaneG.FailEntRel
public import KineticRiesz.Impl.LaneG.FailEntAssembly
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.LaneE.ProdLaw

/-!
# th:failure (iv), node Fiv2 (part d4-2): the Jensen upper bound for `Q°` (lane F)

Source: sec:jointentropy, l.6452-6463: "The upper density bound after permutation is therefore
divided by `M_N`. Volume preservation transfers it to either endpoint and hence to the mixture ...
`b_N` for the positive minimum of `f°` on the compact sets chosen above. By Jensen's inequality on
the union, `... ≤ H(Q°_N | (f°)^{⊗N}) ≤ log M + N log(1/b_N)`."

* `klDiv_symmLaw_le_of_carrier` (unconditional): a law `μ` with Lebesgue density at most `K` on its
  carrier `T`, `f ≥ b` at every member of every configuration of `T`, and at most `G` relabellings
  of any configuration inside `T` give `KL(symmLaw μ | f^{⊗N}) ≤ log (G (K / b^N) / N!)`.
* `klDiv_symmLaw_le_of_ae` (unconditional): the same with "`f ≥ b` at every member" only almost
  surely under `symmLaw μ` (the carrier is shrunk by a `symmLaw μ`-null measurable set).
* `failMix`, `failLaw_eq_symmLaw_failMix`: `Q° = symmLaw` of the equal endpoint mixture (`rfl`).
* `klDiv_failLaw_le_of_Fiii4pos` — CONDITIONAL helper (never a provider, not counted): its hypothesis
  `hpos` is the (iii)↔(iv) interface Workers/F/shared/Fiii4_positivity_iface.lean.txt (LANES 29),
  body verbatim.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat Finset

variable {d N : ℕ}

open Classical in
/-- Jensen upper bound for a label average, carrier form. -/
theorem klDiv_symmLaw_le_of_carrier {f : Phase d → ℝ} (hf : IsProbDensity f)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ] {T : Set (Config d N)} (hT : MeasurableSet T)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ T)) (hμT : μ Tᶜ = 0)
    (hTb : ∀ Z ∈ T, ∀ i, b ≤ f (Z i)) {G : ℕ}
    (hG : ∀ Z : Config d N,
      #{σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ T} ≤ G) :
    klDiv (symmLaw μ) (prodLaw f N) ≤
      ENNReal.ofReal (log (G * (K / b ^ N) / (N ! : ℕ))) := by
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf N
  have hβ : 0 < b ^ N := pow_pos hb N
  obtain ⟨h, hm, h0, hle, hoff, heq⟩ := exists_relDens_of_le (ν := prodLaw f N) hT hK hβ hμ hμT
    (le_prodLaw_of_le hf hb.le hT hTb)
  have : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) :=
    heq ▸ inferInstance
  rw [heq]
  refine klDiv_symmLaw_le (KineticRiesz.LaneE.prodLaw_isSymmetric hf N) hm h0 hle fun Z => ?_
  refine (Finset.card_le_card fun σ hσ => ?_).trans (hG Z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  by_contra hn
  exact hσ (hoff _ hn)

/-- A `symmLaw μ`-null set is `μ`-null. -/
theorem measure_eq_zero_of_symmLaw {μ : Measure (Config d N)} {U : Set (Config d N)}
    (hU : MeasurableSet U) (h0 : symmLaw μ U = 0) : μ U = 0 := by
  rw [symmLaw_apply μ hU] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  · have h1 := (Finset.sum_eq_zero_iff.1 h) 1 (Finset.mem_univ _)
    simpa using h1

open Classical in
/-- Jensen upper bound for a label average, almost-sure positivity form. -/
theorem klDiv_symmLaw_le_of_ae {f : Phase d → ℝ} (hf : IsProbDensity f)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ] {T : Set (Config d N)} (hT : MeasurableSet T)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ T)) (hμT : μ Tᶜ = 0)
    (hTb : ∀ᵐ Z ∂(symmLaw μ), ∀ i, b ≤ f (Z i)) {G : ℕ}
    (hG : ∀ Z : Config d N,
      #{σ : Equiv.Perm (Fin N) | Z ∘ σ ∈ T} ≤ G) :
    klDiv (symmLaw μ) (prodLaw f N) ≤
      ENNReal.ofReal (log (G * (K / b ^ N) / (N ! : ℕ))) := by
  set S : Set (Config d N) := {Z | ∀ i, b ≤ f (Z i)} with hS
  set U := toMeasurable (symmLaw μ) Sᶜ with hUdef
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU0 : μ U = 0 := measure_eq_zero_of_symmLaw hUm (by
    rw [hUdef, measure_toMeasurable]; exact ae_iff.1 hTb)
  have hSU : Sᶜ ⊆ U := subset_toMeasurable _ _
  refine klDiv_symmLaw_le_of_carrier hf (T := T ∩ Uᶜ) (hT.inter hUm.compl) hK hb
    (fun A hA => ?_) ?_ (fun Z hZ => ?_) (G := G) (fun Z => ?_)
  · calc μ A = μ (A ∩ Uᶜ) := by rw [← sdiff_eq, measure_sdiff_null hU0]
      _ ≤ ENNReal.ofReal K * volume (A ∩ Uᶜ ∩ T) := hμ _ (hA.inter hUm.compl)
      _ = ENNReal.ofReal K * volume (A ∩ (T ∩ Uᶜ)) := by
          rw [inter_assoc, inter_comm Uᶜ T]
  · rw [compl_inter, compl_compl]
    exact measure_union_null hμT hU0
  · by_contra hn
    exact hZ.2 (hSU hn)
  · exact (Finset.card_le_card fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.1).trans (hG Z)

/-- The equal mixture of the two endpoint laws of `Q°` (before the label average). -/
@[expose] def failMix (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ) (n : ℕ) :
    Measure (Config d (grpSize d * n)) :=
  mixLaw
    ((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
        (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
      (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
        (-stepH δ.H (grpSize d * n))))
    ((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
        (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
      fun Z i =>
        (srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
            (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) Z i).1,
          srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
            (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) Z i).2))

theorem failLaw_eq_symmLaw_failMix (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ) (n : ℕ) :
    failLaw δ s j lam n = symmLaw (failMix δ s j lam n) := rfl

open Classical in
/-- CONDITIONAL on the (iii)↔(iv) positivity interface Fiii4-pos (hypothesis `hpos`, verbatim body
of Workers/F/shared/Fiii4_positivity_iface.lean.txt): the I4-J+/I4-J0 upper bound
`H(Q° | (f°)^{⊗N}) ≤ log (G (K / b^N) / N!)` for any Lebesgue bound `K` of the endpoint mixture on a
carrier `T` with at most `G` relabellings inside `T`. Never a provider; not counted. -/
theorem klDiv_failLaw_le_of_Fiii4pos (δ : FailData d) (s : ℝ)
    (hpos :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i))
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hδ : IsFailData d s δ)
    (hf : IsProbDensity (failF δ s)) (j : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (T : Set (Config d (grpSize d * n))) (K : ℝ) (G : ℕ), MeasurableSet T → 0 ≤ K →
        IsProbabilityMeasure (failMix δ s j lam n) →
        (∀ A, MeasurableSet A → failMix δ s j lam n A ≤ ENNReal.ofReal K * volume (A ∩ T)) →
        failMix δ s j lam n Tᶜ = 0 →
        (∀ Z : Config d (grpSize d * n),
          #{σ : Equiv.Perm (Fin (grpSize d * n)) | Z ∘ σ ∈ T} ≤ G) →
        klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) ≤
          ENNReal.ofReal (log (G * (K / b ^ (grpSize d * n)) / ((grpSize d * n) ! : ℕ))) := by
  obtain ⟨b, hb, hev⟩ := hpos hs hδ j lam hlam
  refine ⟨b, hb, hev.mono fun n hn T K G hT hK hP hμ hμT hG => ?_⟩
  have := hP
  rw [failLaw_eq_symmLaw_failMix] at hn ⊢
  exact klDiv_symmLaw_le_of_ae hf hT hK hb hμ hμT hn hG

end KineticRiesz.Impl.LaneG.FailEnt
