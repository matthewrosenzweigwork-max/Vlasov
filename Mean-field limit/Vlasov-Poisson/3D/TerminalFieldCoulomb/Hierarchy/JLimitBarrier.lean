import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitOrdinary
import TerminalFieldCoulomb.Hierarchy.JLimitTestWUnif
import TerminalFieldCoulomb.Hierarchy.JLimitVelLpD
import TerminalFieldCoulomb.Hierarchy.JLimitLevelMark
import TerminalFieldCoulomb.Hierarchy.PresMarkTest

/-!
# Barrier branch of the limit `j → ∞` at fixed `N, ζ` (`hier_j_limit`; the corresponding source passage, the corresponding source passage,
the corresponding source passage; advisory A73(a))

Source (the corresponding source passage): "use `E_j` throughout eq:aux and in the prescribed tests, and … mollifications
`f_{0,j}` in the prepared density and initial mark normalizer." (the corresponding source passage): "The prescribed flows and
their first variations converge as well, since `E_j, D_xE_j` converge uniformly and `D_xE` is
uniformly continuous. Thus the normalizers, terminal mass and the bounded test gradients used
below pass to the limit at fixed `N, ζ`. The constants in eq:barrier and eq:ordinary only used the
uniform boundedness of the prescribed field and, for the mark bounds, its first spatial
derivative. Compact weak lower semicontinuity gives the ordinary norm bound for the limiting
initial datum and prescribed field."

`hier_j_limit_barrier`: eq:barrier for the limiting admissible (`C¹`) launch `f₀` and the
limiting `C¹` prescribed field `E` (bounded, `‖DE‖ ≤ B_E`, `DE` uniformly continuous in space
uniformly in time — the corresponding source passage; discharged for the VP field by `approx_field_convergence`), with the
prescribed test marks `w = P_{s,t} e^{dh}/Z` built from the limit `E` and normalized with `f₀`
for every `0 < t ≤ T`, `x`, `ℓ`, `|d| a⁻² ≤ 1`,
`ν ≤ 1`, `a < 1`.

Proof: level `j` uses `E_j = ρ_j ⋆ E`, `f_{0,j}` and the marks `w_j` built from `E_j` and
normalized with `f_{0,j}`; `lem_comparison_GL_full_unif` with the `j`-uniform mark constants of
`testW_mark_unif`; `G_{N,j} → G_N`, `w_j → w`, `∇_v w_j → ∇_v w` pointwise
(`tendsto_testW_fields`, `tendsto_velGradVec_testW_fields`), the time integrals of `D_j`
converge (`tendsto_intervalIntegral_velLpD`), and Fatou (`levelNormQ_le_of_tendsto_integrable`).
Proof-route deviation (strength kept): double Fatou in place of compact weak lsc (as A70).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- **hier_j_limit, barrier branch** (the corresponding source passage; DEPGRAPH `hier_j_limit`, SOURCE_HYPOTHESES:
premises of lem:comparison, barrier branch). For the limiting admissible launch density `f₀` and
test mollifier `φ`: there is `L₀` such that for every `L ≥ L₀`, horizon `T > 0`, field bounds
`M_E, B_E` there are `B_*, C_*, C_A` such that for all parameter sequences with `q ≥ 4`,
`0 < ν ≤ 1` eventually, `q κ²/ν → 0` and `κ C_A |d| T a⁻³ → 0` there is `N₀` such that for
every `N ≥ N₀`, every system launched from the prepared law of `f₀` (`p ≥ 1/2`, `R ≥ 1`) driven
by the ζ-regularized auxiliary dynamics with a `C¹` field `E` (`‖E‖ ≤ M_E`, `‖DE‖ ≤ B_E`, `DE`
uniformly continuous in space uniformly in time), every `0 < t ≤ T`, `a < 1`, `x`, `ℓ`,
`|d| a⁻² ≤ 1` and Brownian `(Ω', P', B_m)` defining the prescribed test, the inverse path maps
`Ψ` satisfy, if `q b² ≤ ν` on `[0, t]`, eq:barrier for the mark
`w(s) = P_{s,t} e^{dh}/Z ∘ toPhaseL` (limit `E`, normalized with `f₀`):
`M_k(s)^{1/q} ≤ 2 e^{16R} B_*^k exp(C_* N ∫₀ˢ D(u)(κ + b(u)) du)`, `k ≤ N`, `s ∈ [0, t]`. -/
theorem hier_j_limit_barrier {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs Cs CA : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧ 1 ≤ CA ∧
    ∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        (_hBE : ∀ t x, ‖DE t x‖ ≤ BE)
        (_huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 < t) (_htT : t ≤ T) (_ha1 : a N < 1) (x : Space) (ℓ : Fin 3)
        (_hd : |d N| * (a N ^ 2)⁻¹ ≤ 1)
        {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Bm : ℝ≥0 → Ω' → Space) (_hBm : IsBrownian3 P' Bm),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s)
              (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t s (toPhaseL z)) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * Bs ^ k *
              Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1))
                  (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
                  (Comparison.kappa (a N) (q N) + b u))) := by
  obtain ⟨fj, hfj, ⟨R₀, M, hRM⟩, hL1, hunif⟩ := exists_launch_mollification_unif hf₀
  obtain ⟨L₁, hL₁⟩ := eventually_acceptMass_launch_ge_half hf₀
  refine ⟨max L₁ 0, fun L hL T hT ME BE hBE => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Cw, CA, hCw1, hCA1, hmark⟩ := testW_mark_unif.{u} hT.le hf₀ hφ ME BE hBE
  obtain ⟨Bs, Cs, hBs, hCs, hbar, -⟩ := lem_comparison_GL_full_unif.{u, u} hL0 hT ME
    (B := Cw) hCw1 R₀ M
  refine ⟨Bs, Cs, CA, hBs, hCs, hCA1, fun q ν a d hq hν h1 h2 => ?_⟩
  obtain ⟨N0, hN0⟩ := hbar q ν a (fun N => CA * |d N| * T * (a N ^ 3)⁻¹) hq hν h1 h2
  obtain ⟨N1, hN1⟩ := hL₁ L ((le_max_left _ _).trans hL)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 hν
  refine ⟨max (max N0 N1) (max N2 N3), fun N hN hN1' Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ
    hζ hζa hb hbpos DE hE hEM hBE₁ huc η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT ha1
    x ℓ hd Ω' _ P' _ Bm hBm => ?_⟩
  have hN0' : N0 ≤ N := le_of_max_le_left (le_of_max_le_left hN)
  have hN1N : N1 ≤ N := le_of_max_le_right (le_of_max_le_left hN)
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_left (le_of_max_le_right hN))
  have hνN := hN3 N (le_of_max_le_right (le_of_max_le_right hN))
  have hνI : ν N ∈ Icc (0 : ℝ) 1 := ⟨hνN.1.le, hνN.2⟩
  have hqpos : 0 < q N := by linarith
  have ha : 0 < a N := hζ.trans hζa
  have hR0 : 0 < R := by linarith
  have htI : t ∈ Ioc 0 T := ⟨ht, htT⟩
  -- the smooth fields `E_j = ρ_j ⋆ E` and the convergence of `E_j, DE_j`
  obtain ⟨ρ, hρ, -⟩ := exists_isMollifierSeq
  obtain ⟨hEj, -, hEconv⟩ := spaceMollify_seq_inputs hρ hE hEM hBE₁
  have hDconv : TendstoUniformly (fun j (p : ℝ × Space) => spaceMollifyDeriv (ρ j) DE p.1 p.2)
      (uncurry DE) atTop := by
    rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
    have : CompleteSpace (Space →L[ℝ] Space) := FiniteDimensional.complete ℝ _
    exact tendstoUniformlyOn_mollify hρ (G := DE) (S := univ)
      (fun r => hE.continuous_deriv.comp (continuous_const.prodMk continuous_id))
      (fun ε hε => by
        obtain ⟨δ, hδ, h⟩ := huc ε hε
        exact ⟨δ, hδ, fun r _ x x' hx => h r x x' hx⟩)
  -- the acceptance masses `p_j` and `p = p_N` (route R2)
  set mj : ℕ → ℝ := fun j => ∫ z : Fin N → Phase,
    (∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) with hmjdef
  have hfjc : ∀ j, Continuous (fj j) := fun j => (hfj j).1.2.1.continuous
  have hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z)) := fun z => hunif.tendsto_at z
  have hmj : Tendsto mj atTop (𝓝 (∫ z : Fin N → Phase,
      (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos))) :=
    tendsto_acceptMass_launch (R := R) hη hL0 hχ hR0 hN1' hfjc (fun j z => (hRM j z).1)
      (fun j z => (hRM j z).2) hpt
  have hpm := eq_mass_of_preparedLaw ((hY₀ 0).mono (ℱ.le 0) le_rfl) hf₀ hη hL0 hχ hR0 hN1'
    (by linarith : 0 < p) hlaw
  rw [← hpm] at hmj
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hN1 η hη χ hχ N hN1N hN1' R hR hfjc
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
  refine ⟨Ψ, hΨ, fun hqb k hk s hs => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have hkN : k + (N - k) = N := Nat.add_sub_cancel' hk
  obtain ⟨hGp2, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  have hGpm := hGp2.continuous.measurable
  have hκ0 : 0 ≤ Comparison.kappa (a N) (q N) := kappa_nonneg' hζ hζa
  have hpq : 0 < q N / (q N - 1) := div_pos hqpos (by linarith)
  have hf₀i : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have hfji : ∀ j, Integrable (fj j) := fun j =>
    (hfj j).1.2.1.continuous.integrable_of_hasCompactSupport (hfj j).1.2.2.1
  -- convergence inputs along the shifted sequence `j = i + J`
  have hconvE' := (TendstoUniformly.shift_nat hEconv J).tendstoUniformlyOn
    (s := Icc 0 T ×ˢ univ)
  have hconvD' := (TendstoUniformly.shift_nat hDconv J).tendstoUniformlyOn
    (s := Icc 0 T ×ˢ univ)
  have huc' : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ →
      ‖DE r x - DE r x'‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := huc ε hε
    exact ⟨δ, hδ, fun r _ x x' hx => h r x x' hx⟩
  have hL1' := hL1.comp (tendsto_add_atTop_nat J)
  -- the marks
  set wl : ℝ → Phase1 → ℝ := fun u z =>
    testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z) with hwl
  set wj : ℕ → ℝ → Phase1 → ℝ := fun i u z => testW P' Bm (ν N)
    (spaceMollify (ρ (i + J)) E) (fj (i + J)) φ (a N) x ℓ (d N) t u (toPhaseL z) with hwj
  have hmk := fun i => testW_mark_backward hφ hBE ha x ℓ (d N) ht P' Bm hBm hνI.1
    (hEj (i + J)).1 (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.1
    (hEj (i + J)).2.2.1 (hEj (i + J)).2.2.2.2.2 (fj (i + J))
  choose h12 hbw K hK using hmk
  have hmu := fun i u (hu : u ∈ Icc 0 t) => hmark P' Bm hBm (ν N) hνI _ _ _ _ (hEj (i + J)).1
    (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.1 (hEj (i + J)).2.2.1
    (hEj (i + J)).2.2.2.2.2 (a N) ha ha1 t htI x ℓ (d N) hd (hfj (i + J)).1 u hu
  have hw0 : ∀ i, ∀ u ∈ Icc 0 t, ∀ z, 0 ≤ wj i u z := fun i u hu z => ((hmu i u hu).1 _).1
  set X : ℝ → ℝ := fun I => 2 * Real.exp (16 * R) * Bs ^ k * Real.exp (Cs * N * I) with hX
  have hX0 : ∀ I, 0 ≤ X I := fun I => by positivity
  set Ij : ℕ → ℝ := fun i => ∫ u in (0 : ℝ)..s,
    velLpD (q N / (q N - 1)) (wj i u) * (Comparison.kappa (a N) (q N) + b u) with hIj
  set Gj : ℕ → PS N → ℝ := fun i => auxDens P
    (preparedDensityPS χ η R (mj (i + J)) (fj (i + J))) (Ψj (i + J)) s with hGjdef
  have hdata := fun i => jlevel_density_data hN1' hW' hψ hξ hζ hζa hb hbpos (hEj (i + J)).1
    (hEj (i + J)).2.1 (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.2.1
    (hEj (i + J)).2.2.2.2.2 (ν N) (hfj (i + J)).1
    ((hfj (i + J)).2.of_le (by simp)) hη hη2 hL0 hχ hχ2 hR0 (hmJpos i) hT
    (hΨj (i + J)) (by linarith : (1 : ℝ) ≤ q N) s hsT
  -- eq:barrier at each level `j` (constants uniform in `j`), transferred to `Ω`
  have hbound : ∀ i, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x)
      (q N) (Gj i) (wj i s) k ≤ X (Ij i) ^ q N := by
    intro i
    have hμ := isProbabilityMeasure_preparedLaw (hfj (i + J)).1 hη hL0 hχ hR0 hN1' (hmJpos i)
    obtain ⟨ℱ', Y', hB, hY₀', hY', hmap⟩ := exists_prod_zetaAux_system hW'
      (volume.withDensity fun y => ENNReal.ofReal
        (preparedDensityPS χ η R (mj (i + J)) (fj (i + J)) y)) hψ hξ hζ ha hb hbpos
      (hEj (i + J)).1.toIsLipSpaceField (ν N)
    obtain ⟨CI, -, hCI⟩ := testW_init_normalized.{u} hT.le (hfj (i + J)).1 hφ ME BE hBE
    obtain ⟨-, -, hint, hnorm⟩ := hCI P' Bm hBm (ν N) hνI _ _ _ _ (hEj (i + J)).1
      (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.1 (hEj (i + J)).2.2.1
      (hEj (i + J)).2.2.2.2.2 (a N) ha ha1 t htI x ℓ (d N) hd
    obtain ⟨Ψ', hΨ', hbd⟩ := hN0 N hN0' hN1' (hfj (i + J)).1
      ((hfj (i + J)).2.of_le (by simp))
      (fun z hz => not_lt.1 fun h => hz ((hRM (i + J) z).1 h))
      (fun z => (le_abs_self _).trans (hRM (i + J) z).2) _ ℱ' hB (ae_of_all _ fun _ _ => rfl)
      hψ hξ hζ hζa hb hbpos (hEj (i + J)).1 (hEj (i + J)).2.1 (hEj (i + J)).2.2.2.1
      (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.2.1 (hEj (i + J)).2.2.2.2.2 hη hη2 hχ hχ2 hR0
      (hmJ i) hY₀' hY' hmap ht.le htT (h12 i) (hbw i) (hw0 i)
      (fun u hu z => by rw [abs_of_nonneg (hw0 i u hu z)]; exact ((hmu i u hu).1 _).2)
      (fun u hu z => (hK i u hu z).2) hint hnorm
      (fun u hu => (hmu i u hu).2.2.trans (by
        have : 0 ≤ CA * |d N| * (a N ^ 3)⁻¹ := by positivity
        nlinarith))
    have h1 := hbd hqb k hk s hs
    have heq : auxDens (P.prod (volume.withDensity fun y => ENNReal.ofReal
        (preparedDensityPS χ η R (mj (i + J)) (fj (i + J)) y)))
        (preparedDensityPS χ η R (mj (i + J)) (fj (i + J))) Ψ' s = Gj i :=
      funext fun z => auxDens_prod_fst _ (fun ω y => homeomorph_eq_of_leftInverse
        (hΨ' s hs.1 (ω, y)) (hΨj (i + J) s hs.1 ω)) z
    rw [heq, one_div] at h1
    exact (Real.rpow_inv_le_iff_of_pos (levelNormQ_nonneg k) (hX0 _) hqpos).1 h1
  -- pointwise convergence `G_{N,j}(s) → G_N(s)`
  have hG : ∀ z, Tendsto (fun i => Gj i z) atTop
      (𝓝 (auxDens P (preparedDensityPS χ η R p f₀) Ψ s z)) := by
    intro z
    have hΨconv := tendsto_pathInv_zetaAux hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField
      (fun j => (hEj j).1.toIsLipSpaceField) hT.le (KE := Real.toNNReal BE)
      (fun j t _ => (spaceMollify_seq_inputs hρ hE hEM hBE₁).2.1 j t) hEconv.tendstoUniformlyOn
      hW'.cont hW'.zero hΨ hΨj s hsT
    refine tendsto_auxDens
      (G₀j := fun i => preparedDensityPS χ η R (mj (i + J)) (fj (i + J)))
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
  -- pointwise convergence of the marks and of their velocity gradients
  have hwconv : ∀ z, Tendsto (fun i => wj i s z) atTop (𝓝 (wl s z)) := fun z =>
    tendsto_testW_fields hBm (ν N) hE (Ej := fun i => spaceMollify (ρ (i + J)) E)
      (DEj := fun i => spaceMollifyDeriv (ρ (i + J)) DE) (fun i => (hEj (i + J)).1) hT.le hBE
      hBE₁ (fun i => (hEj (i + J)).2.2.1) hconvE' hconvD' huc' hφ ha x ℓ (d N) hs.1 hs.2 htT
      hf₀.1 hf₀i hf₀.2.2.2 (fun i => hfji (i + J)) hL1' (toPhaseL z)
  have hI : Tendsto Ij atTop (𝓝 (∫ u in (0 : ℝ)..s,
      velLpD (q N / (q N - 1)) (wl u) * (Comparison.kappa (a N) (q N) + b u))) := by
    refine tendsto_intervalIntegral_velLpD hpq hs.1 (A := CA * |d N| * t * (a N ^ 3)⁻¹)
      (fun i => ?_) (fun i u hu z => (hmu i u ⟨hu.1, hu.2.trans hs.2⟩).2.1 z)
      (fun u hu z => ?_) hκ0 (fun u => (hbpos u).le) hb
    · exact ((continuousOn_velLpD_of_isC12On hpq (h12 i)
        (fun u hu z => (hmu i u hu).2.1 z)).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl)
    · exact tendsto_velGradVec_testW_fields hBm (ν N) hE
        (Ej := fun i => spaceMollify (ρ (i + J)) E)
        (DEj := fun i => spaceMollifyDeriv (ρ (i + J)) DE) (fun i => (hEj (i + J)).1) hT.le hBE
        hBE₁ (fun i => (hEj (i + J)).2.2.1) hconvE' hconvD' huc' hφ ha x ℓ (d N) hu.1
        (hu.2.trans hs.2) htT hf₀.1 hf₀i hf₀.2.2.2 (fun i => hfji (i + J)) hL1' z
  have hMl : Tendsto (fun i => X (Ij i) ^ q N) atTop (𝓝 (X (∫ u in (0 : ℝ)..s,
      velLpD (q N / (q N - 1)) (wl u) * (Comparison.kappa (a N) (q N) + b u)) ^ q N)) := by
    have hc : Continuous fun y => X y ^ q N :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
        fun _ => Or.inr hqpos.le
    exact (hc.tendsto _).comp hI
  -- Fatou (lower semicontinuity of the level norm)
  have hwjm : ∀ i, Measurable (wj i s) := fun i => (isC12On_continuous_slice (h12 i) hs).measurable
  obtain ⟨-, -, hle⟩ := levelNormQ_le_of_tendsto_integrable hkN hGp0 hGpm hqpos (Gj := Gj)
    (wj := fun i => wj i s) (fun i z => (hdata i).2.2.1 z) (fun i z => hw0 i s hs z)
    (fun i => (hdata i).1) hwjm hG hwconv
    (fun i => ae_integrable_markSlice hkN (hdata i).2.1 (hwjm i) (fun z => (hK i s hs z).1))
    (fun i => jlevel_density_data_mark hN1' hW' hψ hξ hζ hζa hb hbpos (hEj (i + J)).1
      (hEj (i + J)).2.1 (hEj (i + J)).2.2.2.1 (hEj (i + J)).2.2.2.2.1 (hEj (i + J)).2.2.1
      (hEj (i + J)).2.2.2.2.2 (ν N) (hfj (i + J)).1 ((hfj (i + J)).2.of_le (by simp)) hη hη2
      hL0 hχ hχ2 hR0 (hmJpos i) ht (hΨj (i + J)) (by linarith : (1 : ℝ) ≤ q N) (h12 i) (hw0 i)
      (fun u hu z => (hK i u hu z).1) (fun u hu z => (hK i u hu z).2) s hs k (N - k) hkN)
    (Eventually.of_forall hbound) hMl
  rw [one_div, Real.rpow_inv_le_iff_of_pos (levelNormQ_nonneg k) (hX0 _) hqpos]
  exact hle

end TerminalFieldCoulomb.Hierarchy
