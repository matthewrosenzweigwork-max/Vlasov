module

public import KineticRiesz.Impl.LaneG.FailEntLower
public import KineticRiesz.Impl.LaneG.FailEntPerm
public import KineticRiesz.Impl.LaneG.FailEntSupport
public import KineticRiesz.Impl.LaneG.FailEntCentral

/-!
# th:failure (iv), node Fiv2 (part d4-5): the lower bound for `Q°` from a central carrier (lane F)

Source: sec:jointentropy, l.6447-6463: "There are `M_N` partitions ... Conversely the total volume
of the central support is at most `C^N M_N N^{-d(m-1)n/s}` ... The two images have at most twice
that volume ... `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N})`."

* `volume_grpBlocks_pi`: `vol(grpBlocks⁻¹' Π T₁) = vol(T₁)^n`;
* `failMix_eq_map`: the `+h` component of `failMix` is the `S`-transfer of the endpoint law;
* `neg_log_le_klDiv_failLaw`: if the central law has a Lebesgue bound `K` on
  `S = grpBlocks⁻¹' Π T₁` (as given by `centralLaw_le`), then
  `-log ((N!/n!) ‖f‖∞^N · 2 vol(T₁)^n) ≤ KL(Q° | f^{⊗N})`. The endpoint union is invariant under
  moving whole groups, so `exists_reps` gives at most `N!/n!` relabelled copies (PRD-40: an upper
  bound on the count, used where an upper bound is needed). No separation is needed here.

UNCONDITIONAL (the central bound is a hypothesis of this generic step; for pairs it comes from the
I1-pos-conditional `internalGrp_le`). Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat Finset

variable {d : ℕ}

theorem volume_grpBlocks_pi {m n : ℕ} {T₁ : Set (Config d m)} (hT₁ : MeasurableSet T₁) :
    volume (grpBlocks (m := m) (n := n) ⁻¹' Set.pi univ fun _ => T₁) = volume T₁ ^ n := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  rw [← Measure.map_apply measurable_grpBlocks (MeasurableSet.univ_pi fun _ => hT₁),
    map_grpBlocks_volume, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The `+h` component of `failMix` is the `S`-transfer of the `+h` endpoint law. -/
theorem failMix_eq_map (δ : FailData d) {s lam : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (j n : ℕ) :
    failMix δ s j lam n =
      mixLaw
        ((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
          (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
            (-stepH δ.H (grpSize d * n))))
        (((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
          (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
            (stepH δ.H (grpSize d * n)))).map (phaseMap (srcS d))) := by
  have hh : 0 ≤ stepH δ.H (grpSize d * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Measure.map_map (measurable_phaseMap' _)
    (measurable_exactFlowAt hs hlam hh (right_mem_Icc.2 (by linarith)))]
  rfl

/-- Fiv2d4-5: the lower bound for `Q°` from a Lebesgue bound of the central law on a block set. -/
theorem neg_log_le_klDiv_failLaw (δ : FailData d) {s lam : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (j n : ℕ)
    {f : Phase d → ℝ} (hf : IsProbDensity f) {M : ℝ} (hfM : ∀ z, f z ≤ M)
    [IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X))]
    {T₁ : Set (Config d (grpSize d))} (hT₁ : MeasurableSet T₁) (hT₁f : volume T₁ ≠ ∞) {K : ℝ}
    (hK : ∀ A, MeasurableSet A →
      centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
        (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) A ≤
      ENNReal.ofReal K * volume (A ∩ grpBlocks ⁻¹' Set.pi univ fun _ => T₁)) :
    ENNReal.ofReal (-log (((grpSize d * n) ! : ℕ) / (n ! : ℕ) *
        (M ^ (grpSize d * n) * (2 * (volume T₁).toReal ^ n)))) ≤
      klDiv (failLaw δ s j lam n) (prodLaw f (grpSize d * n)) := by
  set N := grpSize d * n with hN
  set h := stepH δ.H N with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set μc := centralLaw (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) with hμc
  set S : Set (Config d N) := grpBlocks ⁻¹' Set.pi univ fun _ => T₁ with hSdef
  have hSm : MeasurableSet S := measurable_grpBlocks (MeasurableSet.univ_pi fun _ => hT₁)
  have hμS : μc Sᶜ = 0 := le_antisymm ((hK _ hSm.compl).trans (by simp)) bot_le
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.2 (by linarith)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.2 (by linarith)
  obtain ⟨hTm, hTmv, hTmc, hTmb⟩ := map_exactFlowAt_le_endSet hs hlam hh htm hSm hK hμS
  obtain ⟨hTp', hTpv', hTpc', hTpb'⟩ := map_exactFlowAt_le_endSet hs hlam hh htp hSm hK hμS
  obtain ⟨hTp, hTpv, hTpc, hTpb⟩ := map_phaseMap_le (srcS d) hTp' hTpb' hTpc'
  set Tm := endSet s lam h (-h) S with hTmdef
  set Tp := phaseMap (srcS d).symm ⁻¹' endSet s lam h h S with hTpdef
  have hfm : failMix δ s j lam n = mixLaw (μc.map (exactFlowAt (odeField s lam) (-h) h (-h)))
      ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap (srcS d))) :=
    failMix_eq_map δ hs hlam j n
  have hmix := mixLaw_le_of_le hTmb hTpb hTmc hTpc
  rw [← hfm] at hmix
  have hEm := measurable_exactFlowAt (N := N) hs hlam hh htm
  have hEp := measurable_exactFlowAt (N := N) hs hlam hh htp
  have : IsProbabilityMeasure (failMix δ s j lam n) := by
    rw [hfm]
    have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h (-h))) :=
      (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map
        (phaseMap (srcS d))) := by
      have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h h)) :=
        (Measure.isProbabilityMeasure_map_iff hEp.aemeasurable).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff (measurable_phaseMap' _).aemeasurable).2 inferInstance
    constructor
    rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  -- invariance of the endpoint union under moving whole groups
  have hSinv : ∀ (τ : Equiv.Perm (Fin n)) (Y : Config d N), Y ∘ blkPerm τ ∈ S ↔ Y ∈ S :=
    fun τ Y => comp_blkPerm_mem_grpBlocks_pi_iff T₁ τ Y
  have hinv : ∀ (τ : Equiv.Perm (Fin n)) (Z : Config d N), Z ∘ blkPerm τ ∈ Tm ∪ Tp ↔ Z ∈ Tm ∪ Tp :=
    fun τ Z => by
      have h1 := comp_blkPerm_mem_endSet_iff hs hlam hh htm hSinv τ Z
      have h2 := comp_blkPerm_mem_endSet_iff hs hlam hh htp hSinv τ (phaseMap (srcS d).symm Z)
      simp only [mem_union, hTmdef, hTpdef, mem_preimage, phaseMap_comp_perm, h1, h2]
  have hm0 : 0 < grpSize d := by unfold grpSize; split_ifs <;> norm_num
  obtain ⟨R, hRc, hR⟩ := exists_reps hm0 hinv
  -- the volume of the endpoint union
  have hS1 : volume S = volume T₁ ^ n := volume_grpBlocks_pi hT₁
  set V : ℝ := 2 * (volume T₁).toReal ^ n with hV
  have hV0 : 0 ≤ V := by positivity
  have hvolT : volume (Tm ∪ Tp) ≤ ENNReal.ofReal V := by
    calc volume (Tm ∪ Tp) ≤ volume Tm + volume Tp := measure_union_le _ _
      _ ≤ volume S + volume S := add_le_add hTmv (hTpv.trans_le hTpv')
      _ = ENNReal.ofReal V := by
          rw [hS1, ← two_mul, hV, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT₁f]
  have hlow := neg_log_le_klDiv_symmLaw_of_carrier hf hfM (μ := failMix δ s j lam n)
    (hTm.union hTp) hmix.1 R hR hV0 hvolT
  rw [← failLaw_eq_symmLaw_failMix] at hlow
  refine le_trans (ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log ?_ ?_))) hlow
  · -- positivity of `|R| M^N V`
    obtain ⟨ρ, hρ, -⟩ := hR 1
    have hR0 : (0 : ℝ) < #R := by exact_mod_cast Finset.card_pos.2 ⟨ρ, hρ⟩
    have hM : 0 < M := by
      by_contra hM; push Not at hM
      have h0 : ∀ z, f z = 0 := fun z => le_antisymm ((hfM z).trans hM) (hf.1 z)
      have := hf.2.2; simp only [h0, integral_zero] at this; exact zero_ne_one this
    have hT1 : failMix δ s j lam n (Tm ∪ Tp) = 1 := (prob_compl_eq_zero_iff (hTm.union hTp)).1 hmix.1
    have hvT : volume (Tm ∪ Tp) ≠ 0 := fun h0 => by
      have := hmix.2 _ (hTm.union hTp); rw [hT1, inter_self, h0, mul_zero] at this
      exact one_ne_zero (le_antisymm this bot_le)
    have hVpos : 0 < V := by
      rcases hV0.eq_or_lt with h0 | h0
      · exact absurd (le_antisymm (hvolT.trans (ENNReal.ofReal_eq_zero.2 h0.symm.le).le) bot_le) hvT
      · exact h0
    positivity
  · have hRle : (#R : ℝ) ≤ ((N ! : ℕ) : ℝ) / (n ! : ℕ) := by
      rw [le_div_iff₀ (by exact_mod_cast n.factorial_pos), mul_comm]
      exact_mod_cast hRc
    have hM0 : 0 ≤ M := (hf.1 0).trans (hfM 0)
    exact mul_le_mul_of_nonneg_right hRle (by positivity)

end KineticRiesz.Impl.LaneG.FailEnt
