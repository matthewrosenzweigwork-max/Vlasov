module

public import KineticRiesz.Impl.LaneA.LemEstFieldC2
public import KineticRiesz.LaneE.FlowC1

/-!
# lem:est LE-9a, `C¹` regularity of the comparison flows in the initial point (author A)

For a comparison flow `Ψ` in `IsCompFlow` with nonnegative data and a cutoff in `IsCompCutoff`, the force
`E_{i,u} = ζ S_i + F_u` is `C^{1,1}` uniformly in `i` and `u ∈ [0, T_*]` (`compForce_C11`: `ζ S_i` is smooth with
compact support; `F_u` by `LemEstFieldC2`). E's staged `FlowC1.flow_props` (Gronwall plus Hyers–Ulam, no time
measurability) then gives: every `Ψ_{i,t,u}` is `C¹` in `z`, with `‖DΨ_{i,t,u}‖ ≤ e^{L T_*}` and `DΨ_{i,t,u}`
Lipschitz, uniformly in `i, t, u` (`compFlow_C1`). This is the `z`-regularity input of TC-2 (D), (H) and of LE-17b.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneA.LemEstFlowC1

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2

variable {d : ℕ}

theorem norm_inl_apply (x : Pos d) : ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x‖ = ‖x‖ := by
  simp [Prod.norm_def]

theorem norm_comp_inl_le (A : Phase d →L[ℝ] Pos d) :
    ‖A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [ContinuousLinearMap.comp_apply]
    exact (A.le_opNorm _).trans_eq (by rw [norm_inl_apply])

/-- **`F_u` is `C^{1,1}`**, uniformly in `u ∈ [0, T_*]`. -/
theorem compField_C11 (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (ω : Fin n → ℝ) :
    ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
      HasFDerivAt (compField s f₀ ω Ψ u) (fderiv ℝ (compField s f₀ ω Ψ u) x) x ∧
      ‖fderiv ℝ (compField s f₀ ω Ψ u) x‖ ≤ C ∧
      ∀ x' : Pos d, ‖fderiv ℝ (compField s f₀ ω Ψ u) x - fderiv ℝ (compField s f₀ ω Ψ u) x'‖ ≤
        C * ‖x - x'‖ := by
  obtain ⟨B, R, hreg⟩ := hΨ.regular
  set c : ℝ := B * fieldConst d s R with hc
  set W : ℝ := ∑ j, |ω j| with hW
  refine ⟨W * c, fun u hu x => ?_⟩
  have hc' : ∀ j, ∃ DG : Phase d → (Phase d →L[ℝ] Pos d),
      (∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] compDens f₀ Ψ j u) (DG p) p) ∧
      (∀ p, ‖DG p‖ ≤ c) ∧ ∀ p p', ‖DG p - DG p'‖ ≤ c * ‖p - p'‖ := fun j => by
    obtain ⟨h1, h2, h3⟩ := hreg j u hu
    obtain ⟨DG, -, hD, hDb, hDl⟩ := kTilConv_C11 hd hs0 hsd h1 h3 h2
    exact ⟨DG, hD, hDb, hDl⟩
  choose DG hD hDb hDl using hc'
  have hfun : compField s f₀ ω Ψ u = fun y => ∑ j, ω j •
      (kTil s ⋆[smulBil d, volume] compDens f₀ Ψ j u) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) y) := by
    funext y
    unfold compField
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [densField_eq_conv s ((hreg j u hu).1.continuous.measurable) (fun z => hf₀ _)]
    rfl
  set D : Pos d → (Pos d →L[ℝ] Pos d) := fun y => ∑ j, ω j •
    (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) y)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
    with hDdef
  have hder : ∀ y, HasFDerivAt (compField s f₀ ω Ψ u) (D y) y := fun y => by
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hD j _).comp y (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).hasFDerivAt).const_smul (ω j)
  have hfd : ∀ y, fderiv ℝ (compField s f₀ ω Ψ u) y = D y := fun y => (hder y).fderiv
  refine ⟨by rw [hfd]; exact hder x, ?_, fun x' => ?_⟩
  · rw [hfd, hDdef, hW, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_comp_inl_le _).trans (hDb j _)) (abs_nonneg _)
  · rw [hfd, hfd, hDdef, ← Finset.sum_sub_distrib, hW, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have e : ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x)).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) -
        ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x')).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) =
        ω j • (DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x) -
          DG j (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x')).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) := by
      ext v
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, smul_sub]
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_comp_inl_le _).trans ?_) (abs_nonneg _)
    refine (hDl j _ _).trans (le_of_eq ?_)
    rw [← map_sub, norm_inl_apply]

/-- **`E_{i,u} = ζ S_i + F_u` is `C^{1,1}`**, uniformly in `i` and `u ∈ [0, T_*]`. -/
theorem compForce_C11 (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
      HasFDerivAt (fun y => ζ y • selfForce s q hq N (side i) y + compField s f₀ (gridWeight N side) Ψ u y)
        (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x) x ∧
      ‖fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x‖ ≤ C ∧
      ∀ x' : Pos d, ‖(fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x) -
        (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x' +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x')‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨CF, hCF⟩ := compField_C11 hd hs0 hsd hf₀ hΨ (gridWeight N side)
  have hsel : ∀ i, ∃ C1 : ℝ, ∃ L1 : ℝ≥0, (∀ x, ‖fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x‖ ≤ C1)
      ∧ LipschitzWith L1 (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y)) := fun i => by
    have hc := LemEstForce.contDiff_cutoffSelf s q hq hζ N (side i)
    have hk := LemEstForce.hasCompactSupport_cutoffSelf s q hq hζ N (side i)
    have hc1 := hc.fderiv_right (m := 1) (by simp)
    have hk1 := hk.fderiv (𝕜 := ℝ)
    obtain ⟨C1, hC1⟩ := hk1.exists_bound_of_continuous hc1.continuous
    obtain ⟨L1, hL1⟩ := hc1.lipschitzWith_of_hasCompactSupport hk1 (by simp)
    exact ⟨C1, L1, hC1, hL1⟩
  choose C1 L1 hC1 hL1 using hsel
  set C : ℝ := (∑ i, (|C1 i| + L1 i)) + |CF| with hCdef
  have hC1le : ∀ i, |C1 i| + L1 i ≤ ∑ i, (|C1 i| + L1 i) := fun i =>
    Finset.single_le_sum (f := fun i => |C1 i| + (L1 i : ℝ))
      (fun j _ => add_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)) (Finset.mem_univ i)
  have hS0 : 0 ≤ ∑ i, (|C1 i| + (L1 i : ℝ)) :=
    Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨C, by positivity, fun i u hu x => ⟨?_, ?_, fun x' => ?_⟩⟩
  · have hc := LemEstForce.contDiff_cutoffSelf s q hq hζ N (side i)
    exact ((hc.differentiable (by simp)) x).hasFDerivAt.add (hCF u hu x).1
  · refine (norm_add_le _ _).trans ?_
    have h1 := (hC1 i x).trans ((le_abs_self _).trans (le_add_of_nonneg_right (NNReal.coe_nonneg (L1 i))))
    have h2 := (hCF u hu x).2.1.trans (le_abs_self _)
    linarith [hC1le i]
  · have e : (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x) -
        (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x' +
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x') =
        (fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x -
          fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x') +
        (fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x -
          fderiv ℝ (compField s f₀ (gridWeight N side) Ψ u) x') := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x -
        fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x'‖ ≤ L1 i * ‖x - x'‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact (hL1 i).dist_le_mul x x'
    have h2 := (hCF u hu x).2.2 x'
    have hn := norm_nonneg (x - x')
    have h3 : (L1 i : ℝ) * ‖x - x'‖ ≤ (∑ i, (|C1 i| + L1 i)) * ‖x - x'‖ :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans (hC1le i)) hn
    have h4 : CF * ‖x - x'‖ ≤ |CF| * ‖x - x'‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hn
    rw [hCdef, add_mul]
    linarith

/-- **LE-9a, `C¹` flows.** Every two-time map `Ψ_{i,t,u}` is `C¹`, with derivative bounded and Lipschitz,
uniformly in `i` and `t, u ∈ [0, T_*]` (E's staged `FlowC1.flow_props` with the phase field `(v, E_{i,r}(x))`). -/
theorem compFlow_C1 (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ L M : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      ContDiff ℝ 1 (Ψ i t u) ∧ (∀ z, ‖fderiv ℝ (Ψ i t u) z‖ ≤ L) ∧
      ∀ z z', ‖fderiv ℝ (Ψ i t u) z - fderiv ℝ (Ψ i t u) z'‖ ≤ M * ‖z - z'‖ := by
  obtain ⟨C, hC0, hC⟩ := compForce_C11 hd hs0 hsd hf₀ hζ hΨ
  obtain ⟨Lf, B, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  set K : ℝ := max 1 C with hK
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  refine ⟨Real.exp (K * Tst), C * Real.exp (K * Tst) ^ 2 * (Tst * Real.exp (K * Tst)),
    fun i t ht u hu => ?_⟩
  set E : ℝ → Pos d → Pos d := fun r x =>
    ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ r x with hE
  set DE : ℝ → Pos d → (Pos d →L[ℝ] Pos d) := fun r x =>
    fderiv ℝ (fun y => ζ y • selfForce s q hq N (side i) y) x +
      fderiv ℝ (compField s f₀ (gridWeight N side) Ψ r) x with hDE
  set V : ℝ → Phase d → Phase d := fun r p => (p.2, E r p.1) with hV
  set DV : ℝ → Phase d → (Phase d →L[ℝ] Phase d) := fun r p =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((DE r p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) with hDV
  have hVd : ∀ r ∈ Icc (0 : ℝ) Tst, ∀ p, HasFDerivAt (V r) (DV r p) p := fun r hr p =>
    (hasFDerivAt_snd (p := p)).prodMk ((hC i r hr p.1).1.comp p hasFDerivAt_fst)
  have hDVb : ∀ r ∈ Icc (0 : ℝ) Tst, ∀ p, ‖DV r p‖ ≤ K := fun r hr p => by
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun w => ?_
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖w.2‖ ≤ K * ‖w‖
      exact (norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · show ‖(DE r p.1) w.1‖ ≤ K * ‖w‖
      calc ‖(DE r p.1) w.1‖ ≤ ‖DE r p.1‖ * ‖w.1‖ := (DE r p.1).le_opNorm _
        _ ≤ K * ‖w‖ := mul_le_mul ((hC i r hr p.1).2.1.trans (le_max_right _ _)) (norm_fst_le w)
            (norm_nonneg _) hK0
  have hDVl : ∀ r ∈ Icc (0 : ℝ) Tst, ∀ p p', ‖DV r p - DV r p'‖ ≤ C * ‖p - p'‖ := fun r hr p p' => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) fun w => ?_
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖w.2 - w.2‖ ≤ C * ‖p - p'‖ * ‖w‖
      rw [sub_self, norm_zero]; positivity
    · show ‖(DE r p.1) w.1 - (DE r p'.1) w.1‖ ≤ C * ‖p - p'‖ * ‖w‖
      rw [← sub_apply]
      calc ‖(DE r p.1 - DE r p'.1) w.1‖ ≤ ‖DE r p.1 - DE r p'.1‖ * ‖w.1‖ := (DE r p.1 - DE r p'.1).le_opNorm _
        _ ≤ (C * ‖p - p'‖) * ‖w‖ := by
          refine mul_le_mul (((hC i r hr p.1).2.2 p'.1).trans ?_) (norm_fst_le w) (norm_nonneg _)
            (mul_nonneg hC0 (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le (p - p')) hC0
  have hV0 : ∀ r ∈ Icc (0 : ℝ) Tst, ‖V r 0‖ ≤ max B 0 := fun r hr => by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖(0 : Phase d).2‖ ≤ max B 0
      simp
    · exact ((hLB i r hr).2 _).trans (le_max_left _ _)
  have hZ : ∀ z, ∀ r ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun r => Ψ i t r z) (V r (Ψ i t r z)) (Icc 0 Tst) r := fun z r hr =>
    hΨ.flow_ode i z t ht r hr
  have hZ0 : ∀ z, Ψ i t t z = z := fun z => by rw [hΨ.flow_id i t ht]; rfl
  obtain ⟨h1, h2, h3, -⟩ := LaneE.FlowC1.flow_props (T := Tst) (Z := Ψ i t) ht hu hK0 hC0
    (le_max_right B 0) hVd hDVb hDVl hV0 hZ hZ0
  exact ⟨h1, h2, h3⟩

end KineticRiesz.Impl.LaneA.LemEstFlowC1
