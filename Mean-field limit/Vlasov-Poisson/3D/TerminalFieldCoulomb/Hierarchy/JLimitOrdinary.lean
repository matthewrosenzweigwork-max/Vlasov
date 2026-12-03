import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitLevel
import TerminalFieldCoulomb.Hierarchy.JLimitUnif
import TerminalFieldCoulomb.Hierarchy.JLimitFatouInt
import TerminalFieldCoulomb.Hierarchy.JLimitInverse
import TerminalFieldCoulomb.Hierarchy.JLimitField

/-!
# Ordinary branch of the limit `j → ∞` at fixed `N, ζ` (`hier_j_limit`, `w = 1`; the corresponding source passage)

Source (the corresponding source passage): "The constants in eq:barrier and eq:ordinary only used the uniform boundedness of
the prescribed field … Compact weak lower semicontinuity gives the ordinary norm bound for the
limiting initial datum and prescribed field."

`hier_j_limit_ordinary`: eq:ordinary (`M_k(s) ≤ 2 B_*^k (1 + 2R)^{8k}`, `w = 1`) for the limiting
admissible `C¹` launch density `f₀` and the limiting `C¹` prescribed field `E` (bounded, with
bounded `D_xE`; no second derivative), under the premises of lem:comparison for the ordinary
branch (`q ≥ 4`, `0 < ν ≤ 1`, `q κ² (1 + 2R)^{16}/ν → 0`, `q b² ≤ ν`).

Proof: smooth launches `f_{0,j}` (`exists_launch_mollification_unif`) and fields
`E_j = ρ_j ⋆ E` (`spaceMollify_seq_inputs`); route R2 for `p_j ≥ 1/2`
(`eventually_acceptMass_launch_ge_half`, `L ≥ L₀`, `R ≥ 1`); the `j`-level systems on
`Ω × PS N` (`exists_prod_zetaAux_system`) and `lem_comparison_GL_full_unif` (constants uniform
in `j`); transfer to `Ω` (`auxDens_prod_fst`); `G_{N,j} → G_N` pointwise (`tendsto_auxDens`,
`tendsto_pathInv_zetaAux`, `tendstoUniformly_preparedDensityPS`); Fatou
(`levelNormQ_le_of_tendsto_integrable`, inputs from `jlevel_density_data`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- Shifting the index of a uniformly convergent sequence. -/
theorem TendstoUniformly.shift_nat {α β : Type*} [UniformSpace β] {F : ℕ → α → β} {f : α → β}
    (hF : TendstoUniformly F f atTop) (J : ℕ) :
    TendstoUniformly (fun i => F (i + J)) f atTop :=
  fun s hs => (tendsto_add_atTop_nat J).eventually (hF s hs)

/-- The prepared density is bounded by `p⁻¹ M^N` when `0 ≤ f ≤ M`. -/
theorem abs_preparedDensityPS_le {N : ℕ} {f : Phase → ℝ} (hf : IsAdmissibleDatum f)
    {χ η : ℝ → ℝ} (hχ : IsAcceptCut χ) {R p M : ℝ} (hp : 0 < p) (hM : ∀ z, |f z| ≤ M)
    (y : PS N) : |preparedDensityPS χ η R p f y| ≤ p⁻¹ * M ^ N := by
  rw [abs_of_nonneg (preparedDensityPS_nonneg hf hχ hp.le y)]
  unfold preparedDensityPS
  have h1 : ∏ i, f (phase (y.1 i) (y.2 i)) ≤ M ^ N := by
    calc ∏ i, f (phase (y.1 i) (y.2 i)) ≤ ∏ _i : Fin N, M :=
          Finset.prod_le_prod₀ (fun i _ => hf.1 _) fun i _ => (le_abs_self _).trans (hM _)
      _ = M ^ N := by simp
  have h2 := acceptFactor_mem hχ (R := R) (η := η) y.1
  have h3 : 0 ≤ ∏ i, f (phase (y.1 i) (y.2 i)) := Finset.prod_nonneg fun i _ => hf.1 _
  calc p⁻¹ * (∏ i, f (phase (y.1 i) (y.2 i))) * acceptFactor χ η R N y.1
      ≤ p⁻¹ * (∏ i, f (phase (y.1 i) (y.2 i))) * 1 := by
        gcongr
        exact h2.2
    _ ≤ p⁻¹ * M ^ N := by rw [mul_one]; gcongr

/-- **hier_j_limit, ordinary branch (`w = 1`)** (the corresponding source passage; DEPGRAPH `hier_j_limit`,
SOURCE_HYPOTHESES: premises of lem:comparison, ordinary branch). For the limiting admissible
(`C¹`, compactly supported) launch density `f₀`: there is `L₀` (route R2) such that for every
`L ≥ L₀`, horizon `T > 0` and field bound `M_E` there is `B_* > 0` such that for all parameter
sequences with `q ≥ 4`, `0 < ν ≤ 1` eventually and `q κ² (1 + 2R)^{16}/ν → 0` there is `N₀`
such that for every `N ≥ N₀`, every system launched from the prepared law of `f₀` (normalizer
`p ≥ 1/2`, `R ≥ 1`) and driven by the ζ-regularized auxiliary dynamics with a `C¹` prescribed
field `E` (`‖E‖ ≤ M_E`, `‖D_xE‖` bounded), and every `0 ≤ t ≤ T`, the inverse path maps `Ψ`
satisfy, if `q b² ≤ ν` on `[0, t]`, eq:ordinary
`M_k(s)^{1/q} ≤ 2 B_*^k (1 + 2R)^{8k}` for `1 ≤ k ≤ N`, `s ∈ [0, t]`. -/
theorem hier_j_limit_ordinary {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME : ℝ,
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k) := by
  obtain ⟨fj, hfj, ⟨R₀, M, hRM⟩, -, hunif⟩ := exists_launch_mollification_unif hf₀
  obtain ⟨L₁, hL₁⟩ := eventually_acceptMass_launch_ge_half hf₀
  refine ⟨max L₁ 0, fun L hL T hT ME => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Bs, Cs, hBs, -, -, hord⟩ := lem_comparison_GL_full_unif.{u, u} hL0 hT ME
    (B := 1) le_rfl R₀ M
  refine ⟨Bs, hBs, fun q ν a Rs hq hν hlim => ?_⟩
  obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν hlim
  obtain ⟨N1, hN1⟩ := hL₁ L ((le_max_left _ _).trans hL)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  refine ⟨max N0 (max N1 N2), fun N hN hN1' Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb
    hbpos DE hE hEM BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT => ?_⟩
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hN1N : N1 ≤ N := le_of_max_le_left (le_of_max_le_right hN)
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right (le_of_max_le_right hN))
  have hqpos : 0 < q N := by linarith
  have ha : 0 < a N := hζ.trans hζa
  have hR0 : 0 < Rs N := by linarith
  -- the smooth fields `E_j = ρ_j ⋆ E`
  obtain ⟨ρ, hρ, -⟩ := exists_isMollifierSeq
  obtain ⟨hEj, hLipj, hEconv⟩ := spaceMollify_seq_inputs hρ hE hEM hBE₁
  -- the acceptance masses `p_j` and `p = p_N` (route R2)
  set mj : ℕ → ℝ := fun j => ∫ z : Fin N → Phase,
    (∏ i, fj j (z i)) * acceptFactor χ η (Rs N) N (fun i => (z i).pos) with hmjdef
  have hfjc : ∀ j, Continuous (fj j) := fun j => (hfj j).1.2.1.continuous
  have hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z)) := fun z => hunif.tendsto_at z
  have hmj : Tendsto mj atTop (𝓝 (∫ z : Fin N → Phase,
      (∏ i, f₀ (z i)) * acceptFactor χ η (Rs N) N (fun i => (z i).pos))) :=
    tendsto_acceptMass_launch (R := Rs N) hη hL0 hχ hR0 hN1' hfjc (fun j z => (hRM j z).1)
      (fun j z => (hRM j z).2) hpt
  have hpm := eq_mass_of_preparedLaw ((hY₀ 0).mono (ℱ.le 0) le_rfl) hf₀ hη hL0 hχ hR0 hN1'
    (by linarith : 0 < p) hlaw
  rw [← hpm] at hmj
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hN1 η hη χ hχ N hN1N hN1' (Rs N) hR hfjc
    (fun j z => (hRM j z).1) (fun j z => (hRM j z).2) hpt)
  have hmJ : ∀ i, 1 / 2 ≤ mj (i + J) := fun i => hJ (i + J) (Nat.le_add_left J i)
  have hmJpos : ∀ i, 0 < mj (i + J) := fun i => by linarith [hmJ i]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hRM 0 0).2
  have hb₀ : ∀ z, |f₀ z| ≤ M := fun z => le_of_tendsto' (hpt z).abs fun j => (hRM j z).2
  -- inverse flows of the limit and of the `j`-level systems on `Ω`
  obtain ⟨Ψ, hΨ, -⟩ := exists_invFlow_zetaAux hψ hξ hζ ha hb hbpos hE (ν N) hW'.cont hW'.zero
    hW'.measurable
  have hex := fun j => exists_invFlow_zetaAux hψ hξ hζ ha hb hbpos (hEj j).1 (ν N) hW'.cont
    hW'.zero hW'.measurable
  choose Ψj hΨj hΨjm using hex
  refine ⟨Ψ, hΨ, fun hqb k hk1 hk s hs => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have hkN : k + (N - k) = N := Nat.add_sub_cancel' hk
  obtain ⟨hGp2, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  have hGpm := hGp2.continuous.measurable
  have hX0 : 0 ≤ 2 * Bs ^ k * ordWeight (Rs N) k :=
    (mul_pos (mul_pos two_pos (pow_pos hBs k)) (ordWeight_pos hR0.le k)).le
  set Gj : ℕ → PS N → ℝ := fun i => auxDens P
    (preparedDensityPS χ η (Rs N) (mj (i + J)) (fj (i + J))) (Ψj (i + J)) s with hGjdef
  have hdata := fun i => jlevel_density_data hN1' hW' hψ hξ hζ hζa hb hbpos (hEj (i + J)).1
    (hEj (i + J)).2.1 (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.2.1
    (hEj (i + J)).2.2.2.2.2 (ν N) (hfj (i + J)).1
    ((hfj (i + J)).2.of_le (by simp)) hη hη2 hL0 hχ hχ2 hR0 (hmJpos i) hT
    (hΨj (i + J)) (by linarith : (1 : ℝ) ≤ q N) s hsT
  -- eq:ordinary at each level `j` (constants uniform in `j`), transferred to `Ω`
  have hbound : ∀ i, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x)
      (q N) (Gj i) (fun _ => (1 : ℝ)) k ≤ (2 * Bs ^ k * ordWeight (Rs N) k) ^ q N := by
    intro i
    have hμ := isProbabilityMeasure_preparedLaw (hfj (i + J)).1 hη hL0 hχ hR0 hN1' (hmJpos i)
    obtain ⟨ℱ', Y', hB, hY₀', hY', hmap⟩ := exists_prod_zetaAux_system hW'
      (volume.withDensity fun y => ENNReal.ofReal
        (preparedDensityPS χ η (Rs N) (mj (i + J)) (fj (i + J)) y)) hψ hξ hζ ha hb hbpos
      (hEj (i + J)).1.toIsLipSpaceField (ν N)
    obtain ⟨Ψ', hΨ', hbd⟩ := hN0 N hN0' hN1' (hfj (i + J)).1
      ((hfj (i + J)).2.of_le (by simp))
      (fun z hz => not_lt.1 fun h => hz ((hRM (i + J) z).1 h))
      (fun z => (le_abs_self _).trans (hRM (i + J) z).2) _ ℱ' hB (ae_of_all _ fun _ _ => rfl)
      hψ hξ hζ hζa hb hbpos (hEj (i + J)).1 (hEj (i + J)).2.1 (hEj (i + J)).2.2.2.1
      (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.2.1 (hEj (i + J)).2.2.2.2.2 hη hη2 hχ hχ2 hR0
      (hmJ i) hY₀' hY' hmap ht htT
    have h1 := hbd hqb k hk1 hk s hs
    have heq : auxDens (P.prod (volume.withDensity fun y => ENNReal.ofReal
        (preparedDensityPS χ η (Rs N) (mj (i + J)) (fj (i + J)) y)))
        (preparedDensityPS χ η (Rs N) (mj (i + J)) (fj (i + J))) Ψ' s = Gj i :=
      funext fun z => auxDens_prod_fst _ (fun ω y => homeomorph_eq_of_leftInverse
        (hΨ' s hs.1 (ω, y)) (hΨj (i + J) s hs.1 ω)) z
    rw [heq, one_div] at h1
    exact (Real.rpow_inv_le_iff_of_pos (levelNormQ_hnn (G := fun _ => Gj i)
      (w := fun _ _ => (1 : ℝ)) (t := 0) k 0 ⟨le_rfl, le_rfl⟩) hX0 hqpos).1 h1
  -- pointwise convergence `G_{N,j}(s) → G_N(s)`
  have hG : ∀ z, Tendsto (fun i => Gj i z) atTop
      (𝓝 (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z)) := by
    intro z
    have hΨconv := tendsto_pathInv_zetaAux hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField
      (fun j => (hEj j).1.toIsLipSpaceField) hT.le (KE := Real.toNNReal BE₁)
      (fun j t _ => hLipj j t) hEconv.tendstoUniformlyOn hW'.cont hW'.zero hΨ hΨj s hsT
    refine tendsto_auxDens
      (G₀j := fun i => preparedDensityPS χ η (Rs N) (mj (i + J)) (fj (i + J)))
      (Ψj := fun i => Ψj (i + J)) (fun i => ?_) (C := 2 * M ^ N) (fun i y => ?_)
      (TendstoUniformly.shift_nat (tendstoUniformly_preparedDensityPS hχ (fun j z => (hRM j z).2)
        hb₀ hunif (by linarith : p ≠ 0) hmj) J)
      (continuous_preparedDensityPS hf₀ hη hL0 hχ hR0 hN1')
      (fun ω => (hΨconv ω z).comp (tendsto_add_atTop_nat J))
    · exact ((continuous_preparedDensityPS (hfj (i + J)).1 hη hL0 hχ hR0 hN1').measurable.comp
        ((hΨjm (i + J) s hs.1).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · refine (abs_preparedDensityPS_le (hfj (i + J)).1 hχ (hmJpos i)
        (fun z => (hRM (i + J) z).2) y).trans ?_
      have : (mj (i + J))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (hmJpos i) two_pos]; linarith [hmJ i]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hM0 N)
  -- Fatou (lower semicontinuity of the level norm)
  obtain ⟨-, -, hle⟩ := levelNormQ_le_of_tendsto_integrable hkN hGp0 hGpm hqpos (Gj := Gj)
    (wj := fun _ _ => (1 : ℝ)) (fun i z => (hdata i).2.2.1 z) (fun _ _ => zero_le_one)
    (fun i => (hdata i).1) (fun _ => measurable_const) hG (fun _ => tendsto_const_nhds)
    (fun i => ae_integrable_markSlice_one hkN (hdata i).2.1)
    (fun i => (hdata i).2.2.2 k (N - k) hkN) (Eventually.of_forall hbound) tendsto_const_nhds
  rw [one_div, Real.rpow_inv_le_iff_of_pos (levelNormQ_hnn
    (G := fun _ => auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s)
    (w := fun _ _ => (1 : ℝ)) (t := 0) k 0 ⟨le_rfl, le_rfl⟩) hX0 hqpos]
  exact hle

end TerminalFieldCoulomb.Hierarchy
