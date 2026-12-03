import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitFull
import TerminalFieldCoulomb.Hierarchy.MarkedLevels
import TerminalFieldCoulomb.Hierarchy.MarkedBridge
import TerminalFieldCoulomb.Hierarchy.ZetaAgreement
import TerminalFieldCoulomb.Hierarchy.WellposedFull

/-!
# Removal of the local regularization: the terminal mass (`hier_zeta_limit`; the corresponding source passage)

Source (the corresponding source passage): "At each fixed `N`, couple the exact auxiliary and regularized local systems with
the same initial state and noise. Almost surely the exact path has a positive minimum separation
on `[0,T]`. For smaller `ζ` the paths coincide by uniqueness. Thus the terminal mass estimate
passes to the exact law by bounded convergence at fixed `N`."

The terminal mass is `M_0(t) = H_0(t) = Z^{-N} E_aux exp(d ∑_j K_a^ℓ(x − X_j(t)))` (eq:zero,
the corresponding source passage); its estimate is eq:barrier at `k = 0`, `s = t` (the corresponding source passage).

* `preparedDensityPS_bound_ball`: the prepared launch density is bounded and supported in a ball.
* `levelNormQ_zero_eq`: `levelNormQ … 0 = |H_0|^q` (`P_0 = 1`, `Fin 0 → Phase1` is a point).
* `expKernelSum_cont_bdd`: the eq:zero observable is continuous and bounded.
* `hier_zeta_limit_mass`: for the EXACT auxiliary system (drift `auxDrift`, collision-free strong
  solution with lifetime `⊤` a.s., as `wellposed_full`/`aux_wellposed` provide), launched from the
  prepared law of `f₀`, with the prescribed test of the limit field normalized with `f₀`:
  `Z^{-N} E exp(d ∑_j K_a^ℓ(x − X_j(t))) ≤ 2 e^{16R} exp(C_* N ∫₀ᵗ D(u)(κ + b(u)) du)` for every
  `0 ≤ t ≤ T`. Proof: `ζₙ = a/(n+2)`; eq:barrier at `k = 0`, `s = t` for the `ζₙ`-systems
  (`hier_j_limit_full`) with `marked_zero_full` and `testW_self_eq_expMark`; bounded convergence
  `tendsto_integral_zeta` (pathwise agreement, `zeta_pathwise_agreement_seq`).
  Constants `C_*, C_A` are those of `hier_j_limit_full` (independent of `ζ`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- The prepared launch density of an admissible (`C¹`) datum is bounded and vanishes outside a
ball (the corresponding source passage). -/
theorem preparedDensityPS_bound_ball {N : ℕ} {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) :
    (∃ M₀ : ℝ, ∀ y, preparedDensityPS (N := N) χ η R p f₀ y ≤ M₀) ∧
      ∃ R' : ℝ, 0 ≤ R' ∧ ∀ y, preparedDensityPS (N := N) χ η R p f₀ y ≠ 0 → ‖y‖ ≤ R' := by
  have hc := continuous_preparedDensityPS (p := p) hf₀ hη hL hχ hR hN
  have hS0 : IsCompact (phaseL ⁻¹' tsupport f₀) :=
    phaseL.toHomeomorph.isClosedEmbedding.isCompact_preimage hf₀.2.2.1
  have hKc : IsCompact (((fun z : Fin N → Space × Space => (fun i => (z i).1, fun i => (z i).2)))
      '' Set.pi univ fun _ => phaseL ⁻¹' tsupport f₀) :=
    (isCompact_univ_pi fun _ => hS0).image (by fun_prop)
  have hs : HasCompactSupport (preparedDensityPS (N := N) χ η R p f₀) := by
    refine HasCompactSupport.intro hKc fun y hy => ?_
    by_contra hne
    apply hy
    refine ⟨fun i => (y.1 i, y.2 i), ?_, rfl⟩
    simp only [Set.mem_pi, mem_univ, true_implies]
    intro i
    by_contra hi
    apply hne
    have : f₀ (phase (y.1 i) (y.2 i)) = 0 := image_eq_zero_of_notMem_tsupport hi
    unfold preparedDensityPS
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
    simp
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun y => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y)⟩
  · obtain ⟨R', hR'⟩ := hs.isCompact.isBounded.exists_norm_le
    exact ⟨max R' 0, le_max_right _ _, fun y hy =>
      (hR' y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩

/-- Level zero of the weighted norm: `levelNormQ N G_p q G w 0 = |H_0|^q`. -/
theorem levelNormQ_zero_eq {N : ℕ} (Gp : Space → ℝ) (q : ℝ) (G : PS N → ℝ) (w : Phase1 → ℝ) :
    levelNormQ N Gp q G w 0 =
      |markedMarginalCast 0 N (Nat.zero_add N) G w (fun j => isEmptyElim j)| ^ q := by
  rw [levelNormQ_eq (Nat.zero_add N)]
  have hv : (volume : Measure (Fin 0 → Phase1)) = Measure.dirac (fun j => isEmptyElim j) := by
    rw [volume_pi]; exact Measure.pi_of_empty _ _
  rw [hv, integral_dirac]
  simp [retWeight, Comparison.weightP, Real.norm_eq_abs]

/-- The terminal observable `exp(d ∑_j K_a^ℓ(x − X_j))` of eq:zero is continuous and bounded. -/
theorem expKernelSum_cont_bdd {N : ℕ} {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Space) (ℓ : Fin 3) (d : ℝ) :
    Continuous (fun y : PS N => Real.exp (d * ∑ j : Fin N, kernelComponent φ a x ℓ (y.1 j))) ∧
      ∃ C : ℝ, ∀ y : PS N,
        ‖Real.exp (d * ∑ j : Fin N, kernelComponent φ a x ℓ (y.1 j))‖ ≤ C := by
  have hc : Continuous (kernelComponent φ a x ℓ) :=
    (hφ.contDiff_kernelComponent ha x ℓ).continuous
  refine ⟨Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    hc.comp ((continuous_apply j).comp continuous_fst))), ?_⟩
  obtain ⟨-, B, hB⟩ := expMark_measurable_bounded hφ ha x ℓ d 1
  refine ⟨B ^ N, fun y => ?_⟩
  have h := prod_expMark φ a x ℓ d 1 (fun j => ((y.1 j, y.2 j) : Phase1))
  simp only [inv_one, one_pow, one_mul] at h
  rw [← h, Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ j, |expMark φ a x ℓ d 1 ((y.1 j, y.2 j) : Phase1)| ≤ ∏ _j : Fin N, B :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hB _
    _ = B ^ N := by simp

/-- **hier_zeta_limit, terminal mass** (the corresponding source passage: "the terminal mass estimate passes to the exact law
by bounded convergence at fixed `N`"). eq:barrier at `k = 0`, `s = t` for the exact auxiliary law,
`H_0(t) = Z^{-N} E exp(d ∑_j K_a^ℓ(x − X_j(t)))` (eq:zero), with the constants and parameter
regime of `hier_j_limit_full` and every `0 ≤ t ≤ T`. -/
theorem hier_zeta_limit_mass {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Cs CA : ℝ, 0 ≤ Cs ∧ 1 ≤ CA ∧
    ∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW : HRS.IsBrownianFiltration P ℱ W)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        (_hBE : ∀ t x, ‖DE t x‖ ≤ BE)
        (_huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T) (_ha1 : a N < 1) (x : Space) (ℓ : Fin 3)
        (_hd : |d N| * (a N ^ 2)⁻¹ ≤ 1)
        {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Bm : ℝ≥0 → Ω' → Space) (_hBm : IsBrownian3 P' Bm),
      (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        (testZ P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t)⁻¹ ^ N *
            ∫ ω, Real.exp (d N * ∑ j : Fin N, kernelComponent φ (a N) x ℓ ((Y t ω).1 j)) ∂P ≤
          2 * Real.exp (16 * R) *
            Real.exp (Cs * N * ∫ u in (0 : ℝ)..t,
              velLpD (q N / (q N - 1))
                (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
                (Comparison.kappa (a N) (q N) + b u)) := by
  obtain ⟨L₁, hL₁⟩ := hier_j_limit_full.{u} hf₀ hφ
  refine ⟨max L₁ 0, fun L hL T hT ME BE hBE => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Bs, Cs, CA, -, hCs, hCA, hbar, -⟩ := hL₁ L ((le_max_left _ _).trans hL) hT ME BE hBE
  refine ⟨Cs, CA, hCs, hCA, fun q ν a d hq hν h1 h2 => ?_⟩
  obtain ⟨N0, hN0⟩ := hbar q ν a d hq hν h1 h2
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N2, fun N hN hN1 Ω mΩ P _ ℱ W hW ψ ξ b E hψ hξ ha hb hbpos DE hE hEM hBE₁ huc
    η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT ha1 x ℓ hd Ω' _ P' _ Bm hBm
    hqb => ?_⟩
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN)
  have hqpos : 0 < q N := by linarith
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  set Zc := testZ P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t with hZc
  set g : PS N → ℝ := fun y =>
    Real.exp (d N * ∑ j : Fin N, kernelComponent φ (a N) x ℓ (y.1 j)) with hg
  set Bd := 2 * Real.exp (16 * R) *
    Real.exp (Cs * N * ∫ u in (0 : ℝ)..t,
      velLpD (q N / (q N - 1))
        (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
        (Comparison.kappa (a N) (q N) + b u)) with hBd
  -- the regularization parameters `ζₙ = a/(n+2) → 0⁺`
  set ζn : ℕ → ℝ := fun n => a N / ((n : ℝ) + 2) with hζn
  have hζpos : ∀ n, 0 < ζn n := fun n => div_pos ha (by positivity)
  have hζa : ∀ n, ζn n < a N := fun n => by
    simp only [hζn]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hζ0 : Tendsto ζn atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa using this.inv_tendsto_atTop.const_mul (a N) |>.congr fun n => by
      simp [hζn, div_eq_mul_inv]
  -- global strong solutions of the ζₙ-regularized systems (same data and noise)
  have hex := fun n => exists_zetaAux_strong hW hψ hξ (hζpos n) ha hb hbpos hE.toIsLipSpaceField
    (ν N) Y₀ hY₀
  choose Yn hYn using hex
  -- launch density data
  obtain ⟨⟨M₀, hM₀⟩, R', hR', hsupp⟩ :=
    preparedDensityPS_bound_ball (N := N) (p := p) hf₀ hη hL0 hχ hR0 hN1
  have hG₀m := (continuous_preparedDensityPS (p := p) hf₀ hη hL0 hχ hR0 hN1).measurable
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  -- the level bound for every `n`
  have hlev : ∀ n, Zc⁻¹ ^ N * ∫ ω, g (Yn n t ω) ∂P ≤ Bd := by
    intro n
    obtain ⟨Ψ, hΨ, hbd⟩ := hN0 N hN0' hN1 P ℱ hW (ae_of_all _ fun _ _ => rfl) hψ hξ (hζpos n)
      (hζa n) hb hbpos hE hEM hBE₁ huc hη hη2 hχ hχ2 hR hp hY₀ (hYn n) hlaw ht htT ha1 x ℓ hd P'
      Bm hBm
    have h0 := hbd hqb 0 (Nat.zero_le _) t ⟨ht, le_rfl⟩
    rw [levelNormQ_zero_eq, one_div, Real.rpow_rpow_inv (abs_nonneg _) hqpos.ne', pow_zero,
      mul_one, intervalIntegral.integral_congr (g := fun u => velLpD (q N / (q N - 1))
        (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
        (Comparison.kappa (a N) (q N) + b u)) (fun _ _ => rfl)] at h0
    -- inverse-flow data at time `t`
    have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ (hζpos n) ha hb hbpos hE.toIsLipSpaceField N
    have hΨμ : ∀ ω, MeasurePreserving (Ψ t ω) volume volume := fun ω => by
      obtain ⟨Φ, hΦμ, h1, -⟩ := zetaAuxPath_transported_density hψ hξ (hζpos n) ha hb hbpos hE N
        (ν := ν N) (hW.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ (ζn n) (a N) b E N)
          (noiseVec N (ν N)) (fun s => W s ω) y)
        (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW.cont ω) (hW.zero ω) y) ht
      rwa [homeomorph_eq_of_leftInverse (hΨ t ht ω) h1]
    obtain ⟨Ψ', hΨ', hΨ'm⟩ := exists_invFlow_zetaAux hψ hξ (hζpos n) ha hb hbpos hE (ν N)
      hW.cont hW.zero hW.measurable
    have hjm : Measurable fun pr : Ω × PS N => Ψ t pr.1 pr.2 := by
      have e : (fun pr : Ω × PS N => Ψ t pr.1 pr.2) = fun pr => Ψ' t pr.1 pr.2 := funext fun pr =>
        by rw [homeomorph_eq_of_leftInverse (hΨ t ht pr.1) (hΨ' t ht pr.1)]
      rw [e]; exact hΨ'm t ht
    have hw : (fun z : Phase1 => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t t (toPhaseL z)) =
        expMark φ (a N) x ℓ (d N) Zc := funext fun z => by
      rw [toPhaseL_apply]
      exact testW_self_eq_expMark hBm (ν N) hE.toIsLipSpaceField f₀ φ (a N) x ℓ (d N) t z.1 z.2
    have hz := marked_zero_full hW (ae_of_all _ fun _ _ => rfl) hψ hξ (hζpos n) ha hb hbpos hE
      hEM hY₀ (hYn n) hG₀m hG₀0 hM₀ hR' hsupp hlaw ht (Ψ t) (hΨ t ht) hΨμ hjm hφ x ℓ (d N) Zc
    rw [hw] at h0
    unfold auxDens at h0
    rw [hz] at h0
    exact (le_abs_self _).trans h0
  -- bounded convergence `ζₙ → 0`
  obtain ⟨hgc, C, hgC⟩ := expKernelSum_cont_bdd (N := N) hφ ha x ℓ (d N)
  have hlim := tendsto_integral_zeta hW hψ hξ ha hb hbpos hE.toIsLipSpaceField hY hτ hYU hζpos
    hζ0 hYn hgc.measurable hgC ht
  exact le_of_tendsto' (hlim.const_mul (Zc⁻¹ ^ N)) hlev

end TerminalFieldCoulomb.Hierarchy
