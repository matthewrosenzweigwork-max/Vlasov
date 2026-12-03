import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaLimitDual

/-!
# Removal of the local regularization: ordinary bound and assembly (`hier_zeta_limit`; the corresponding source passage)

Source (the corresponding source passage): "For `w = 1` the limiting marginal has the same norm bound. Indeed, on compacts off
the retained diagonals the weights agree for small `ζ`, weak compactness in `L^q` identifies the
density with the weak limit of the actual marginals, and exhaustion gives the global bound. There
is zero limiting mass on diagonals."

* `zetaAux_invFlow_meas`: measure preservation / joint measurability of the inverse flow.
* `zetaAux_labelMarginal`: at fixed `ζ`, the law of ANY `k` distinct labels `ι` has the density
  `markedMarginalCast k m _ G_N 1` of the first `k` labels (relabel invariance: symmetric
  prepared density, equivariant drift, `zetaAux_integral_relabel`; `exists_perm_extend`).
* `hier_zeta_limit_ordinary`: for the exact auxiliary law, every `s ∈ [0,t]`, `1 ≤ k ≤ N`, and
  distinct labels `ι : Fin k ↪ Fin N`, `Law(Z_ι(s)) = H_k dZ` with
  `‖P_k H_k‖_q ≤ 2 B_*^k (1 + 2R/k)^{8k}` (`P_k` with the exact `g_L`; `B_*` of the ordinary
  branch of `hier_j_limit_full`). Zero diagonal mass from `hYU` and `τ = ⊤` a.s.
* `hier_zeta_limit`: terminal mass (`hier_zeta_limit_mass`) ∧ ordinary bound, with one `L₀` and
  the noise in the modification form `W'`/`W`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- The configuration of the labels `ι i`, `i < k`, in the marked carrier. -/
theorem measurable_labelProj {N k : ℕ} (ι : Fin k ↪ Fin N) :
    Measurable fun (y : PS N) (i : Fin k) => ((y.1 (ι i), y.2 (ι i)) : Phase1) := by
  fun_prop

/-- Measure preservation and joint measurability of an inverse flow of the `ζ`-regularized
system at a time `s ≥ 0` (as in `hier_zeta_limit_mass`). -/
theorem zetaAux_invFlow_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W) {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ν : ℝ} {s : ℝ}
    (hs : 0 ≤ s) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W s ω) y t) = y) :
    (∀ ω, MeasurePreserving (Ψ s ω) volume volume) ∧
      Measurable fun pr : Ω × PS N => Ψ s pr.1 pr.2 := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  refine ⟨fun ω => ?_, ?_⟩
  · obtain ⟨Φ, hΦμ, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N
      (ν := ν) (hW.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W s ω) y)
      (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW.cont ω) (hW.zero ω) y) hs
    rwa [homeomorph_eq_of_leftInverse (hΨ s hs ω) h1]
  · obtain ⟨Ψ', hΨ', hΨ'm⟩ := exists_invFlow_zetaAux hψ hξ hζ ha hb hbpos hE ν
      hW.cont hW.zero hW.measurable
    have e : (fun pr : Ω × PS N => Ψ s pr.1 pr.2) = fun pr => Ψ' s pr.1 pr.2 := funext fun pr =>
      by rw [homeomorph_eq_of_leftInverse (hΨ s hs pr.1) (hΨ' s hs pr.1)]
    rw [e]; exact hΨ'm s hs

/-- **The `ζ`-level marginal of arbitrary distinct labels** (relabel invariance, the corresponding source passage): for the
`ζ`-regularized system launched from the symmetric prepared law, the law of the labels `ι` has the
density `H_k = markedMarginalCast k m _ G_N 1` of the first `k` labels. -/
theorem zetaAux_labelMarginal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ mΩ} {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y)
    {s : ℝ} (hs : 0 ≤ s) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W s ω) y t) = y)
    {k m : ℕ} (hkm : k + m = N) (ι : Fin k ↪ Fin N)
    (φ : (Fin k → Phase1) → ℝ) (hφ : Measurable φ) {c : ℝ} (hc : ∀ Z, |φ Z| ≤ c) :
    ∫ ω, φ (fun i => ((Y s ω).1 (ι i), (Y s ω).2 (ι i))) ∂P =
      ∫ Z, φ Z * markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (fun _ => 1) Z := by
  obtain ⟨hΨμ, hjm⟩ := zetaAux_invFlow_meas hW hψ hξ hζ ha hb hbpos hE hs Ψ hΨ
  obtain ⟨-, -, hmarg⟩ := zetaAux_markedMarginal_cast k m hkm hW (ae_of_all _ fun _ _ => rfl) hψ
    hξ hζ ha hb hbpos hE hEM hY₀ hY hG₀m hG₀0 hG₀M hR hsupp hlaw hs (Ψ s) (hΨ s hs) hΨμ hjm
    (w := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp)
  have hinj : Function.Injective fun i : Fin k => Fin.cast hkm (Fin.castAdd m i) :=
    fun i i' h => Fin.castAdd_injective k m (Fin.cast_injective hkm h)
  obtain ⟨σ, hσ⟩ := exists_perm_extend ⟨_, hinj⟩ ι
  set Xf : PS N → Fin k → Phase1 := fun y => (markSplit k m (castPS hkm.symm y)).1 with hXf
  have hXfm : Measurable Xf :=
    (markSplit k m).measurable.fst.comp (measurable_castPS hkm.symm)
  have hX : ∀ y : PS N, (fun i => ((y.1 (ι i), y.2 (ι i)) : Phase1)) = Xf (relabel σ y) :=
    fun y => funext fun i => by
      rw [hXf]; dsimp only
      rw [markSplit_castPS_fst hkm, relabel_apply]
      have := hσ i
      simp only [Function.Embedding.coeFn_mk] at this
      dsimp only
      rw [this]
  calc ∫ ω, φ (fun i => ((Y s ω).1 (ι i), (Y s ω).2 (ι i))) ∂P
      = ∫ ω, (φ ∘ Xf) (relabel σ (Y s ω)) ∂P := by simp_rw [hX]; rfl
    _ = ∫ ω, (φ ∘ Xf) (Y s ω) ∂P :=
        zetaAux_integral_relabel hW hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField (hY₀ 0) hY hG₀m
          hlaw σ (hG₀σ σ) hs (hφ.comp hXfm) (c := c) fun y => hc _
    _ = ∫ Z, φ Z * markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (fun _ => 1) Z := by
        have h := hmarg φ hφ ⟨c, hc⟩
        simp only [Finset.prod_const_one, mul_one] at h
        exact h.symm

/-- **hier_zeta_limit, ordinary bound** (the corresponding source passage: "For `w = 1` the limiting marginal has the same
norm bound … There is zero limiting mass on diagonals."). For the EXACT auxiliary system (drift
`auxDrift`, collision-free strong solution with lifetime `⊤` a.s.) launched from the prepared law
of `f₀`, in the parameter regime and with the constant `B_*` of the ordinary branch of
`hier_j_limit_full`: for every `s ∈ [0, t]`, every `1 ≤ k ≤ N` and every choice of `k` distinct
labels `ι`, the law of `(X_{ι i}(s), V_{ι i}(s))_{i<k}` has a density `H_k` and
`‖P_k H_k‖_q ≤ 2 B_*^k (1 + 2R/k)^{8k}`, `P_k` with the exact local potential `g_L`. -/
theorem hier_zeta_limit_ordinary {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
      ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
        ∃ H : (Fin k → Phase1) → ℝ, Measurable H ∧ (∀ Z, 0 ≤ H Z) ∧
          P.map (fun ω (i : Fin k) => ((Y s ω).1 (ι i), (Y s ω).2 (ι i))) =
            volume.withDensity (fun Z => ENNReal.ofReal (H Z)) ∧
          Integrable (fun Z => ‖retWeight N (potentialLocal ψ (a N)) Z * H Z‖ ^ q N) ∧
          (∫ Z, ‖retWeight N (potentialLocal ψ (a N)) Z * H Z‖ ^ q N) ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k := by
  obtain ⟨L₁, hL₁⟩ := hier_j_limit_full.{u} hf₀ hφ
  refine ⟨max L₁ 0, fun L hL T hT ME BE hBE => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Bs, -, -, hBs, -, -, -, hord⟩ := hL₁ L ((le_max_left _ _).trans hL) hT ME BE hBE
  refine ⟨Bs, hBs, fun q ν a Rs hq hν h1 => ?_⟩
  obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N2, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM
    BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT hqb k hk1 hkN ι s hs
    => ?_⟩
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN)
  have hq1 : 1 < q N := by linarith
  have hR0 : 0 < Rs N := by linarith
  have hp0 : 0 < p := by linarith
  have hYw := isAdditiveSDESolution_of_ae_eq_noise hae hY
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
  have hex := fun n => exists_zetaAux_strong hW' hψ hξ (hζpos n) ha hb hbpos hE.toIsLipSpaceField
    (ν N) Y₀ hY₀
  choose Yn hYn using hex
  -- the `ζₙ`-level ordinary bounds and densities
  have hlev := fun n => hN0 N hN0' hN1 P ℱ hW' (ae_of_all _ fun _ _ => rfl) hψ hξ (hζpos n)
    (hζa n) hb hbpos hE hEM hBE₁ hη hη2 hχ hχ2 hR hp hY₀ (hYn n) hlaw ht htT
  choose Ψ hΨ hdens hbd using hlev
  -- launch density data
  set G₀ := preparedDensityPS (N := N) χ η (Rs N) p f₀ with hG₀
  obtain ⟨⟨M₀, hM₀⟩, R', hR', hsupp⟩ :=
    preparedDensityPS_bound_ball (N := N) (p := p) hf₀ hη hL0 hχ hR0 hN1
  have hG₀m : Measurable G₀ :=
    (continuous_preparedDensityPS (p := p) hf₀ hη hL0 hχ hR0 hN1).measurable
  have hG₀0 : ∀ y, 0 ≤ G₀ y := preparedDensityPS_nonneg (N := N) (η := η) (R := Rs N) hf₀ hχ hp0.le
  have hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y :=
    fun σ y => preparedDensityPS_relabel χ η (Rs N) p f₀ σ y
  set m := N - k with hm
  have hkm : k + m = N := Nat.add_sub_cancel' hkN
  set ρ : ℕ → (Fin k → Phase1) → ℝ := fun n =>
    markedMarginalCast k m hkm (auxDens P G₀ (Ψ n) s) (fun _ => 1) with hρ
  have hXm := measurable_labelProj (N := N) ι
  have hYsm : Measurable (Y s) := (hY.adapted s).mono (ℱ.le s) le_rfl
  have hρm : ∀ n, Measurable (ρ n) := fun n =>
    measurable_markedMarginalCast k m hkm (hdens n s hs.1).2.1 measurable_const
  have hρ0 : ∀ n Z, 0 ≤ ρ n Z := fun n Z =>
    markedMarginal_nonneg k m (fun _ => (hdens n s hs.1).2.2.1 _) (fun _ => zero_le_one) Z
  refine exists_density_of_zeta_limit P hψ ha hq1 (hXm.comp hYsm) ?_
    (Xn := fun n ω i => ((Yn n s ω).1 (ι i), (Yn n s ω).2 (ι i))) ?_ hζpos hζa hζ0 hρm hρ0
    ?_ ?_ ?_
  · filter_upwards [hτ] with ω hω i i' hii'
    have := hYU ω s hs.1 (by rw [hω]; exact WithTop.coe_lt_top s)
    exact this (ι i) (ι i') (ι.injective.ne hii')
  · rintro g hg ⟨C, hC⟩
    exact tendsto_integral_zeta hW' hψ hξ ha hb hbpos hE.toIsLipSpaceField hYw hτ hYU hζpos hζ0
      hYn (g := fun y => g (fun i => (y.1 (ι i), y.2 (ι i)))) (hg.comp hXm) (C := C)
      (fun y => (Real.norm_eq_abs _).le.trans (hC _)) hs.1
  · rintro n φ' hφ' ⟨c, hc⟩
    exact zetaAux_labelMarginal hW' hψ hξ (hζpos n) ha hb hbpos hE hEM hY₀ (hYn n) hG₀m hG₀0 hM₀
      hR' hsupp hlaw hG₀σ hs.1 (Ψ n) (hΨ n) hkm ι φ' hφ' hc
  · intro n
    obtain ⟨hGp2, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ (hζpos n) (hζa n)
    obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ (hζpos n) ha
    obtain ⟨hΨμ, hjm⟩ := zetaAux_invFlow_meas hW' hψ hξ (hζpos n) ha hb hbpos hE hs.1 (Ψ n) (hΨ n)
    obtain ⟨CH, hCH⟩ := zetaAux_markedMarginal_bounded_cast k m hkm hW' hψ hξ (hζpos n) ha hb
      hbpos hE.toIsLipSpaceField hEM (ν N) hG₀m hG₀0 hM₀ hR' hsupp hs.1 (Ψ n s) (hΨ n s hs.1) hjm
      (w := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp)
    obtain ⟨-, hpoly, -⟩ := zetaAux_markedMarginal_cast k m hkm hW' (ae_of_all _ fun _ _ => rfl)
      hψ hξ (hζpos n) ha hb hbpos hE hEM hY₀ (hYn n) hG₀m hG₀0 hM₀ hR' hsupp hlaw hs.1 (Ψ n s)
      (hΨ n s hs.1) hΨμ hjm (w := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp)
    set e := ⌈16 * (k : ℝ) * q N⌉₊ + 0
    have hpe : Integrable fun Z => (1 + ‖Z‖) ^ e * ρ n Z := hpoly e
    have hHc : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ e) * ‖ρ n Z‖ₑ ≤
        ENNReal.ofReal (∫ Z, (1 + ‖Z‖) ^ e * ρ n Z) := by
      rw [ofReal_integral_eq_lintegral_ofReal hpe
        (ae_of_all _ fun Z => mul_nonneg (by positivity) (hρ0 n Z))]
      refine le_of_eq (lintegral_congr fun Z => ?_)
      rw [ENNReal.ofReal_mul (by positivity), Real.enorm_of_nonneg (hρ0 n Z)]
    have hI := integrable_retWeight_mul_rpow (N := N) (k := k) hGp0 hGB hGp2.continuous.measurable
      (le_max_right CH 0) hq1.le (hρm n) (hρ0 n)
      (fun Z => (le_abs_self _).trans ((hCH Z).trans (le_max_left _ _)))
      (integral_nonneg fun Z => mul_nonneg (by positivity) (hρ0 n Z)) hHc
    refine hI.congr (ae_of_all _ fun Z => ?_)
    have h0 : 0 ≤ retWeight N (fun x => potentialSmooth ψ (ζn n) x - potentialSmooth ψ (a N) x) Z *
        ρ n Z := mul_nonneg (Comparison.weightP_pos (N := N) hGp0
      (fun i => WithLp.toLp 2 (Z i))).le (hρ0 n Z)
    beta_reduce
    rw [Real.norm_of_nonneg h0]
  · intro n
    have := hbd n hqb k hk1 hkN s hs
    rwa [levelNormQ_eq hkm] at this

/-- **hier_zeta_limit** (the corresponding source passage): removal of the local regularization at fixed `N`. Both
conclusions for the EXACT auxiliary law, with one threshold `L₀` and, for each `L, T, M_E, B_E`,
the constants `B_*` (ordinary branch) and `C_*, C_A` (terminal mass) of `hier_j_limit_full`:
(1) the terminal mass estimate (eq:barrier at `k = 0`, `s = t`) for every `0 ≤ t ≤ T`;
(2) for `w = 1`, every `s ∈ [0, t]`, `1 ≤ k ≤ N` and distinct labels `ι`, the law of the labels
`ι` at time `s` has a density `H_k` with `‖P_k H_k‖_q ≤ 2 B_*^k (1 + 2R/k)^{8k}`.
The noise is given as a modification `W'` of `W` (Brownian filtration for `W'`). -/
theorem hier_zeta_limit {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs Cs CA : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧ 1 ≤ CA ∧
    (∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
        (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
        Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
        Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
          (𝓝 0) →
        ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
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
                  (Comparison.kappa (a N) (q N) + b u))) ∧
    (∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
        (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
        Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
          (𝓝 0) →
        ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
          {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
          (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
          (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
          (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
          (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
          {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
          (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
          {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
          {Y : ℝ → Ω → PS N}
          (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
            (noiseVec N (ν N)) Y₀ τ Y)
          (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
          (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
          (_hlaw : P.map Y₀ =
            volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
          {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
        (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ ι : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
          ∃ H : (Fin k → Phase1) → ℝ, Measurable H ∧ (∀ Z, 0 ≤ H Z) ∧
            P.map (fun ω (i : Fin k) => ((Y s ω).1 (ι i), (Y s ω).2 (ι i))) =
              volume.withDensity (fun Z => ENNReal.ofReal (H Z)) ∧
            Integrable (fun Z => ‖retWeight N (potentialLocal ψ (a N)) Z * H Z‖ ^ q N) ∧
            (∫ Z, ‖retWeight N (potentialLocal ψ (a N)) Z * H Z‖ ^ q N) ^ (1 / q N) ≤
              2 * Bs ^ k * ordWeight (Rs N) k) := by
  obtain ⟨Lm, hLm⟩ := hier_zeta_limit_mass.{u} hf₀ hφ
  obtain ⟨Lo, hLo⟩ := hier_zeta_limit_ordinary.{u} hf₀ hφ
  refine ⟨max Lm Lo, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨Cs, CA, hCs, hCA, hmass⟩ := hLm L ((le_max_left _ _).trans hL) hT ME BE hBE
  obtain ⟨Bs, hBs, hord⟩ := hLo L ((le_max_right _ _).trans hL) hT ME BE hBE
  refine ⟨Bs, Cs, CA, hBs, hCs, hCA, fun q ν a d hq hν h1 h2 => ?_, hord⟩
  obtain ⟨N0, hN0⟩ := hmass q ν a d hq hν h1 h2
  refine ⟨N0, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE hEM hBE₁ huc
    η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT ha1 x ℓ hd Ω' _ P' _ Bm hBm
    => ?_⟩
  exact hN0 N hN hN1 P ℱ hW' hψ hξ ha hb hbpos hE hEM hBE₁ huc hη hη2 hχ hχ2 hR hp hY₀
    (isAdditiveSDESolution_of_ae_eq_noise hae hY) hτ hYU hlaw ht htT ha1 x ℓ hd P' Bm hBm

end TerminalFieldCoulomb.Hierarchy
