module
public import KineticRiesz.Pro.CorEqualCompare
public import KineticRiesz.Impl.LaneA.LemEstHessEv

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstC2Ev KineticRiesz.Impl.LaneA.LemEstC2Field
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ} {β : ℝ}

theorem cutoff_self_lip_equal {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {Tst : ℝ} {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ (∀ N, 0 ≤ a N) ∧ ∀ᶠ N in atTop, ∀ i : Fin N, ∀ x x',
      ‖ζ x • selfForce s q hq (count β q N) (side β N q i) x - ζ x' • selfForce s q hq (count β q N) (side β N q i) x'‖ ≤
        a N * ‖x - x'‖ := by
  have hζ' := hζ
  obtain ⟨hcd, -, hcs, ⟨δ, hδ, hζ0⟩, -⟩ := hζ'
  have hK : IsCompact (tsupport ζ) := hcs
  have hrad : ∀ x ∈ tsupport ζ, ∀ l, δ ≤ planeRadius q hq l x := by
    intro x hx l
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : Pos d | planeRadius q hq l y < δ} :=
      isOpen_lt (continuous_planeRadius q hq l) continuous_const
    have hev : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact hζ0 y ⟨l, hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx
  obtain ⟨e0, he0, _, hev0⟩ := exact_self_force_rate hq0 hs0 hβ hrate hK hδ 0
  obtain ⟨e1, he1, _, hev1⟩ := exact_self_force_rate hq0 hs0 hβ hrate hK hδ 1
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcd.continuous
  obtain ⟨M', hM'⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hcd.continuous_fderiv (by simp))
  refine ⟨fun N => |M| * |e1 N| + |M'| * |e0 N|, ?_, fun N => by positivity, ?_⟩
  · have := ((he1.abs.const_mul |M|).add (he0.abs.const_mul |M'|))
    simpa using this
  filter_upwards [hev0, hev1] with N hN0 hN1
  intro i x x'
  set S := selfForce s q hq (count β q N) (side β N q i) with hS
  have hc := LemEstForce.contDiff_cutoffSelf s q hq hζ (count β q N) (side β N q i)
  have hdiff := hc.differentiable (by simp)
  have hbd : ∀ y, ‖fderiv ℝ (fun x => ζ x • S x) y‖ ≤ |M| * |e1 N| + |M'| * |e0 N| := by
    intro y
    by_cases hy : y ∈ tsupport ζ
    · have hr := hrad y hy
      have hSd : DifferentiableAt ℝ S y :=
        (LemEstForce.contDiffAt_selfForce s q hq (count β q N) (side β N q i)
          (fun l => lt_of_lt_of_le hδ (hr l)) (n := 1)).differentiableAt (by simp)
      have hζd : DifferentiableAt ℝ ζ y := (hcd.differentiable (by simp)) y
      rw [show (fun x => ζ x • S x) = ζ • S from rfl, (hζd.hasFDerivAt.smul hSd.hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        have h1 := hN1 i y hy hr
        rw [norm_iteratedFDeriv_one] at h1
        have hMy : |ζ y| ≤ |M| := by
          have := hM y
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_abs_self M)
        exact mul_le_mul hMy (h1.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        have h0 := hN0 i y hy hr
        rw [norm_iteratedFDeriv_zero] at h0
        exact mul_le_mul ((hM' y).trans (le_abs_self _)) (h0.trans (le_abs_self _)) (norm_nonneg _)
          (abs_nonneg _)
    · have hev : (fun x => ζ x • S x) =ᶠ[𝓝 y] fun _ => (0 : Pos d) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Pos d) y).fderiv, norm_zero]
      positivity
  exact LemEstC1Gap.lip_of_deriv_bound (fun y => (hdiff y).hasFDerivAt) hbd x x'

theorem exact_compFlow_C1 (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → c * ε ≤ 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
        ‖(Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w')‖ ≤ ε * ‖w - w'‖ ∧
        ‖Ψ i t 0 w - Ψ i t 0 w'‖ ≤ 2 * c * ‖w - w'‖ := by
  obtain ⟨AE1, AE2, Af1, Af2, Rf, c, -, -, -, -, hc0, hC1⟩ :=
    LemEstC1Ref.compFlow_C1_ref hd hs0 hsd hbump hTst hT hΦ
  refine ⟨c, hc0, fun ε hε hcε => ?_⟩
  obtain ⟨eΦ, N₁, heΦ, hclose⟩ := exact_compFlow_close hd hs0 hsd hbump hTst hT hΦ hζ hq0 hβ hrate
  obtain ⟨a, ha, ha0, hlip⟩ := cutoff_self_lip_equal hs0 hζ hq0 hβ hrate
  set fc1 : ℝ := fieldConst d s (Rf + 1) with hfc1
  set fc2 : ℝ := fieldConst d s (Rf + 1 + 1) with hfc2
  set Kc : ℝ := 1 + 1 * fc2 * (2 * c) * (Af1 + Af2) * ε + (1 + AE1) + AE2 +
    1 * fc2 * (2 * c) * (Af1 + Af2) * c with hKc
  have hg : Tendsto (fun N => |eΦ N|) atTop (𝓝 0) := by simpa using heΦ.abs
  have hb : Tendsto (fun N => a N + 1 * (Af2 * |eΦ N| * fc2 + 2 * (Af1 * |eΦ N|) * fc1)) atTop (𝓝 0) := by
    have := ha.add ((((hg.const_mul Af2).mul_const fc2).add
      (((hg.const_mul Af1).const_mul 2).mul_const fc1)).const_mul 1)
    simpa using this
  have hsm : Tendsto (fun N => (a N + 1 * (Af2 * |eΦ N| * fc2 + 2 * (Af1 * |eΦ N|) * fc1) +
      AE2 * |eΦ N|) * c * Tst * Real.exp (Kc * Tst)) atTop (𝓝 0) := by
    have := (((hb.add (hg.const_mul AE2)).mul_const c).mul_const Tst).mul_const (Real.exp (Kc * Tst))
    simpa using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((((hlip.and
    (eventually_gt_atTop (0:ℕ))).and
    (hg.eventually (gt_mem_nhds one_pos))).and (hb.eventually (gt_mem_nhds one_pos))).and
    (hsm.eventually (gt_mem_nhds hε))).and (eventually_ge_atTop N₁))
  refine ⟨N₀, fun N hN Ψ hΨ => ?_⟩
  obtain ⟨⟨⟨⟨⟨hlN, hnpos⟩, hg1⟩, hb1⟩, hsmN⟩, hN1⟩ := hN₀ N hN
  exact hC1 N ζ (count β q N) (side β N q) Ψ hζ hΨ (sum_gridWeight hnpos) (a N) |eΦ N| ε (ha0 N) (abs_nonneg _) hε hlN
    (fun i t ht z => (hclose N hN1 Ψ hΨ i t ht z).trans (le_abs_self _)) hg1.le hb1.le hcε hsmN


theorem cutoff_self_iter_equal {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {Tst : ℝ} {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i : Fin N, ∀ y,
      ‖iteratedFDeriv ℝ k (fun x => ζ x • selfForce s q hq (count β q N) (side β N q i) x) y‖ ≤ C := by
  have hζ' := hζ
  obtain ⟨hcd, -, hcs, ⟨δ, hδ, hζ0⟩, -⟩ := hζ'
  have hK : IsCompact (tsupport ζ) := hcs
  have hrad : ∀ x ∈ tsupport ζ, ∀ l, δ ≤ planeRadius q hq l x := by
    intro x hx l
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : Pos d | planeRadius q hq l y < δ} :=
      isOpen_lt (continuous_planeRadius q hq l) continuous_const
    have hev : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact hζ0 y ⟨l, hy⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx
  have hS : ∀ m : Fin (k + 1), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ i : Fin N,
      ∀ x ∈ tsupport ζ, (∀ l, δ ≤ planeRadius q hq l x) →
        ‖iteratedFDeriv ℝ m (selfForce s q hq (count β q N) (side β N q i)) x‖ ≤ e N := fun m => by
    obtain ⟨a,ha,_,h⟩ := exact_self_force_rate hq0 hs0 hβ hrate hK hδ m
    exact ⟨a,ha,h⟩
  choose e he hev using hS
  have hZ : ∀ m : ℕ, ∃ Z : ℝ, ∀ x, ‖iteratedFDeriv ℝ m ζ x‖ ≤ Z := fun m =>
    (hcs.iteratedFDeriv m).exists_bound_of_continuous (hcd.continuous_iteratedFDeriv (by simp))
  choose Z hZ using hZ
  refine ⟨∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * |Z m|, Finset.sum_nonneg fun m _ => by positivity, ?_⟩
  have hsmall : ∀ m : Fin (k + 1), ∀ᶠ N in atTop, e m N ≤ 1 := fun m =>
    (he m).eventually (ge_mem_nhds one_pos)
  filter_upwards [eventually_all.2 hev, eventually_all.2 hsmall] with N hN hN1
  intro i y
  set S := selfForce s q hq (count β q N) (side β N q i) with hSdef
  by_cases hy : y ∈ tsupport ζ
  · -- Leibniz rule on the open set where all plane radii exceed `δ / 2`
    set U : Set (Pos d) := {x | ∀ l, δ / 2 < planeRadius q hq l x} with hU
    have hUo : IsOpen U := by
      rw [hU, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_planeRadius q hq l)
    have hyU : y ∈ U := fun l => lt_of_lt_of_le (by linarith) (hrad y hy l)
    have hSc : ContDiffOn ℝ k S U := fun x hx =>
      (LemEstForce.contDiffAt_selfForce s q hq (count β q N) (side β N q i)
        (fun l => lt_trans (by linarith) (hx l))).contDiffWithinAt
    have hLb := norm_iteratedFDerivWithin_smul_le (hcd.of_le (by exact_mod_cast le_top)).contDiffOn hSc
      hUo.uniqueDiffOn hyU (n := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hUo hyU] at hLb
    refine hLb.trans (Finset.sum_le_sum fun m hm => ?_)
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [iteratedFDerivWithin_of_isOpen m hUo hyU, iteratedFDerivWithin_of_isOpen (k - m) hUo hyU]
    have hkm : k - m < k + 1 := by omega
    have h1 := hN ⟨k - m, hkm⟩ i y hy (hrad y hy)
    have h2 := hN1 ⟨k - m, hkm⟩
    have h3 : ‖iteratedFDeriv ℝ (k - m) S y‖ ≤ 1 := h1.trans h2
    have h4 : ‖iteratedFDeriv ℝ m ζ y‖ ≤ |Z m| := (hZ m y).trans (le_abs_self _)
    have hch : (0 : ℝ) ≤ k.choose m := Nat.cast_nonneg _
    calc (k.choose m : ℝ) * ‖iteratedFDeriv ℝ m ζ y‖ * ‖iteratedFDeriv ℝ (k - m) S y‖
        ≤ (k.choose m : ℝ) * |Z m| * 1 := by gcongr
      _ = (k.choose m : ℝ) * |Z m| := mul_one _
  · have hy' : y ∉ tsupport (fun x => ζ x • S x) := fun h =>
      hy (tsupport_smul_subset_left (fun x => ζ x) (fun x => S x) h)
    have h0 : iteratedFDeriv ℝ k (fun x => ζ x • S x) y = 0 := by
      by_contra hne
      exact hy' (support_iteratedFDeriv_subset k hne)
    rw [h0, norm_zero]
    exact Finset.sum_nonneg fun m _ => by positivity


theorem exact_compFlow_C11 (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ ℓ M : ℝ, 0 ≤ ℓ ∧ 0 ≤ M ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
        ContDiff ℝ 1 (Ψ i t 0) ∧ (∀ z, ‖fderiv ℝ (Ψ i t 0) z‖ ≤ ℓ) ∧
        ∀ z z', ‖fderiv ℝ (Ψ i t 0) z - fderiv ℝ (Ψ i t 0) z'‖ ≤ M * ‖z - z'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := hζ'
  obtain ⟨c, hc0, hC1⟩ := exact_compFlow_C1 hd hs0 hsd hbump hTst hT hΦ hζ hq0 hβ hrate
  have hε : (0 : ℝ) < 1 / (2 * (c + 1)) := by positivity
  have hcε : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₁, hN₁⟩ := hC1 _ hε hcε
  obtain ⟨K, δ, Rb, Mb, N₂, -, -, -, hKRM⟩ := exact_compFlow_KRM hd hs0 hsd hbump hTst hT hζ hq0 hβ hrate
  obtain ⟨hf2, H₁, H₂, hH₁0, hH₂0, hH₁, hH₂⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨Cs1, hCs10, hev1⟩ := cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 1
  obtain ⟨Cs2, hCs20, hev2⟩ := cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 2
  have hℓ0 : 0 ≤ 2 * c := by positivity
  have hfc : 0 ≤ fieldConst d s Rb := fieldConst_nonneg hsd1 Rb
  have hL0 : 0 ≤ max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) := le_trans zero_le_one (le_max_left _ _)
  have hA₂0 : 0 ≤ Cs2 + H₂ * (2 * c) * (2 * c) * fieldConst d s Rb := by positivity
  have hB₂0 : 0 ≤ H₁ * fieldConst d s Rb := by positivity
  obtain ⟨τ, hτ, hsmall⟩ := LemEstC2Step.exists_tau hℓ0 hB₂0 hL0
  refine ⟨2 * c, 2 * ((2 * c) * (Cs2 + H₂ * (2 * c) * (2 * c) * fieldConst d s Rb) *
      Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ) ^ 2 *
      (τ * Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ))) * ⌈Tst / τ⌉₊ *
      (2 * Real.exp (max 1 (Cs1 + H₁ * (2 * c) * fieldConst d s Rb) * τ) ^ 2) ^ ⌈Tst / τ⌉₊,
    hℓ0, by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((((hev1.and hev2).and
    (eventually_gt_atTop (0:ℕ))).and (eventually_ge_atTop N₁)).and
    (eventually_ge_atTop N₂))
  refine ⟨N₀, fun N hN Ψ hΨ => ?_⟩
  obtain ⟨⟨⟨⟨hS1, hS2⟩, hnpos⟩, hN1⟩, hN2⟩ := hN₀ N hN
  have hW : ∑ j, |gridWeight (count β q N) (side β N q) j| = 1 := by
    rw [← sum_gridWeight (β:=β) (q:=q) hnpos]
    refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
    simp only [gridWeight]
    positivity
  obtain ⟨_, Mp, hC1p⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  obtain ⟨_, Bf, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd1 hs0 hsd1 hζ hΨ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hGℓ : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z, ‖fderiv ℝ (Ψ j r 0) z‖ ≤ 2 * c := fun j r hr z => by
    have hl : LipschitzWith (2 * c).toNNReal (Ψ j r 0) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hℓ0]
      exact (hN₁ N hN1 Ψ hΨ j r hr x y).2
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_eq (Real.coe_toNNReal _ hℓ0)
  have hGM : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z z',
      ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ max Mp 0 * ‖z - z'‖ := fun j r hr z z' =>
    ((hC1p j r hr 0 h0T).2.2 z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- the mean field at time `r`, given a bound `X` of `Lip DΨ_{j,r,0}` for all species
  have hfield : ∀ r ∈ Icc (0 : ℝ) Tst, ∀ X : ℝ, 0 ≤ X →
      (∀ j z z', ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ X * ‖z - z'‖) → ∀ x : Pos d,
      HasFDerivAt (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r)
        (fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) x) x ∧
      ‖fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) x‖ ≤ H₁ * (2 * c) * fieldConst d s Rb ∧
      ∀ x' : Pos d, ‖fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) x -
          fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) x'‖ ≤
        (H₂ * (2 * c) * (2 * c) + H₁ * X) * fieldConst d s Rb * ‖x - x'‖ := by
    intro r hr X hX0 hX x
    have hcf := LemEstC2Field.compField_C11_const hd1 hs0 hsd1 hf₀ (Ψ := Ψ) (u := r)
      (gridWeight (count β q N) (side β N q)) (R := Rb) (B₁ := H₁ * (2 * c)) (B₂ := H₂ * (2 * c) * (2 * c) + H₁ * X)
      (fun j => (hreg j r hr).1) (fun j y hy => ((hKRM N hN2 Ψ hΨ j r hr).1 y hy).2)
      (fun j y => (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j r hr 0 h0T).1 hX0 (hGℓ j r hr)
        (hX j) y).1)
      (fun j y => (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j r hr 0 h0T).1 hX0 (hGℓ j r hr)
        (hX j) y).2) x
    rw [hW, one_mul, one_mul] at hcf
    obtain ⟨h1, h2, h3⟩ := hcf
    exact ⟨h1, h2, h3⟩
  have hsc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) := fun i =>
    LemEstForce.contDiff_cutoffSelf s q hq hζ (count β q N) (side β N q i)
  have hs1 : ∀ i x, ‖fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) x‖ ≤ Cs1 := fun i x => by
    have := hS1 i x
    rwa [norm_iteratedFDeriv_one] at this
  have hs2 : ∀ i x x', ‖fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) x -
      fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) x'‖ ≤ Cs2 * ‖x - x'‖ := fun i x x' => by
    have hdiff : Differentiable ℝ (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y)) :=
      ((hsc i).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
    have hb : ∀ y, ‖fderiv ℝ (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y)) y‖ ≤ Cs2 :=
      fun y => by
        have := hS2 i y
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff y) (fun y _ => hb y)
      (mem_univ x') (mem_univ x)
  have hE : ∀ i, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
      HasFDerivAt (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y +
          compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r y)
        (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) x) x := fun i r hr x =>
    (((hsc i).differentiable (by simp)) x).hasFDerivAt.add
      (hfield r hr _ (le_max_right Mp 0) (fun j => hGM j r hr) x).1
  have key := LemEstC2Step.uniform_lip (κ := Fin N) (E := Phase d) (T := Tst)
    (Gm := fun i r => Ψ i r 0) (Z := Ψ)
    (V := fun i r p => (p.2, ζ p.1 • selfForce s q hq (count β q N) (side β N q i) p.1 +
      compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r p.1))
    (DV := fun i r p => (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) p.1 +
        fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) p.1).comp
        (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))))
    (Bv := max Bf 0) hτ hℓ0 hL0 hA₂0 hB₂0 (le_max_right _ _) hsmall
    (fun i t ht u hu => hΨ.flow_comp i t ht u hu 0 h0T)
    (fun i t ht z => by rw [hΨ.flow_id i t ht]; rfl)
    (fun i z t ht r hr => hΨ.flow_ode i z t ht r hr)
    (fun i r hr => (hC1p i r hr 0 h0T).1) hGℓ ⟨max Mp 0, hGM⟩
    (fun i r hr p => hasFDerivAt_snd.prodMk ((hE i r hr p.1).comp p hasFDerivAt_fst))
    (fun i r hr p => dv_norm_le ((norm_add_le _ _).trans (add_le_add (hs1 i p.1)
      (hfield r hr _ (le_max_right Mp 0) (fun j => hGM j r hr) p.1).2.1)))
    (fun i r hr => by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · show ‖(0 : Phase d).2‖ ≤ max Bf 0
        simp
      · exact ((hLB i r hr).2 _).trans (le_max_left _ _))
    (fun r hr X hX0 hX i p p' => by
      refine dv_lip_le (by positivity) ?_
      have e : (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) p.1 +
            fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) p.1) -
          (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) p'.1 +
            fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) p'.1) =
          (fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) p.1 -
            fderiv ℝ (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) p'.1) +
          (fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) p.1 -
            fderiv ℝ (compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ r) p'.1) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := hs2 i p.1 p'.1
      have h2 := (hfield r hr X hX0 hX p.1).2.2 p'.1
      have hn := norm_nonneg (p.1 - p'.1)
      nlinarith)
    (fun i z z' => by
      show fderiv ℝ (Ψ i 0 0) z = fderiv ℝ (Ψ i 0 0) z'
      rw [hΨ.flow_id i 0 h0T, fderiv_id, fderiv_id])
  exact fun i t ht => ⟨(hC1p i t ht 0 h0T).1, hGℓ i t ht, key i t ht⟩


theorem exact_compFlow_hess (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hb : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ (B : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
        ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)} ∧
        ∀ z : Phase d, 0 < h (Ψ i t 0 z) → ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun z' => h (Ψ i t 0 z')) z‖ ≤ B := by
  have hcpos : 0 < c := Impl.LaneF.bump_c_pos hb
  obtain ⟨ℓ, M, hℓ, hM, N₀, hC11⟩ := exact_compFlow_C11 hd hs0 hsd hb hTst hT hζ hq0 hβ hrate
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hb.1
  have hh2 : ContDiff ℝ 2 h := hh.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨R₀, hR₀⟩ := hb.2.2.2.2.1.isBounded.subset_closedBall (0 : Phase d)
  have hKc : IsCompact (closedBall (0 : Phase d) R₀) := isCompact_closedBall _ _
  have hcont0 : Continuous h := hh2.continuous
  have hcont1 : Continuous (fderiv ℝ h) := hh2.continuous_fderiv (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨H₀, hH₀⟩ := hKc.exists_bound_of_continuousOn hcont0.continuousOn
  obtain ⟨H₁, hH₁⟩ := hKc.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨H₂, hH₂⟩ := IsCompact.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ h)) hKc hcont2.continuousOn
  refine ⟨max H₀ (max (H₁ * ℓ) (H₂ * ℓ * ℓ + H₁ * M)), N₀, fun N hN Ψ hΨ i t ht => ?_⟩
  obtain ⟨hGc, hGL, hGM⟩ := hC11 N hN Ψ hΨ i t ht
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  set G : Phase d → Phase d := Ψ i t 0 with hGdef
  have hGd : Differentiable ℝ G := hGc.differentiable one_ne_zero
  have hU : IsOpen {z | 0 < h (G z)} := isOpen_lt continuous_const (hcont0.comp hGc.continuous)
  have hUK : ∀ z ∈ {z | 0 < h (G z)}, G z ∈ closedBall (0 : Phase d) R₀ := fun z hz =>
    hR₀ (subset_closure hz)
  refine ⟨?_, fun z hz k hk => ?_⟩
  · have hμ : ContDiff ℝ 2 (compDens f₀ Ψ i t) := (hreg i t ht).1
    have hμeq : ∀ z ∈ {z | 0 < h (G z)}, compDens f₀ Ψ i t z / c = Real.exp (-1 / h (G z)) := by
      intro z hz
      have hz' : 0 < h (Ψ i t 0 z) := hz
      show f₀ (Ψ i t 0 z) / c = _
      rw [hb.2.2.1]
      simp only [hz', ↓reduceIte]
      field_simp
      rfl
    have hlog : ContDiffOn ℝ 2 (fun z => Real.log (compDens f₀ Ψ i t z / c)) {z | 0 < h (G z)} :=
      ((hμ.div_const c).contDiffOn).log fun z hz => by
        rw [hμeq z hz]; exact (Real.exp_pos _).ne'
    have hdiv : ContDiffOn ℝ 2 (fun z => -1 / Real.log (compDens f₀ Ψ i t z / c))
        {z | 0 < h (G z)} :=
      contDiffOn_const.div hlog fun z hz => by
        rw [hμeq z hz, Real.log_exp]
        have hz' : 0 < h (G z) := hz
        exact div_ne_zero (by norm_num) hz'.ne'
    refine hdiv.congr fun z hz => ?_
    have hz' : 0 < h (G z) := hz
    show h (G z) = -1 / Real.log (compDens f₀ Ψ i t z / c)
    rw [hμeq z hz, Real.log_exp]
    field_simp
  · have hz' : G z ∈ closedBall (0 : Phase d) R₀ := hUK z hz
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      exact (hH₀ _ hz').trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      have e : fderiv ℝ (fun z' => h (G z')) z = (fderiv ℝ h (G z)).comp (fderiv ℝ G z) :=
        fderiv_comp (g := h) (f := G) z ((hh2.differentiable (by norm_num)) _) (hGd z)
      rw [e]
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      exact mul_le_mul (hH₁ _ hz') (hGL z) (norm_nonneg _) ((norm_nonneg _).trans (hH₁ _ hz'))
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      refine ((LemEstHess.hess_bound hh2 hGc hℓ hM hGL hGM (convex_closedBall 0 R₀) hH₁ hH₂ hU hUK
        hz).trans ?_)
      exact (le_max_right _ _).trans (le_max_right _ _)


end KineticRiesz.Pro.EqualGrid
