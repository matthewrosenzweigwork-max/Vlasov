module

public import KineticRiesz.Impl.LaneA.LemEstPicGlob
public import KineticRiesz.Impl.LaneAH.LemEstRefC2
public import KineticRiesz.Impl.LaneA.LemEstPicRef
public import KineticRiesz.Impl.LaneA.LemEstPicOrder2
public import KineticRiesz.Impl.LaneA.LemEstC1Ev
public import KineticRiesz.Impl.LaneA.LemEstCloseEv
public import KineticRiesz.Impl.LaneA.LemEstC2Field
public import KineticRiesz.Impl.LaneA.LemEstForce
public import KineticRiesz.Impl.LaneA.BumpIdent
public import KineticRiesz.Impl.LaneF.DyadicMeans
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Frozen.LaneF.BumpWith
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsCompCutoff
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.rieszTMax

/-!
# lem:est LE-8i (author A): the export `∃ Ψ, IsCompFlow` (conjunct C2a of the frozen `lem_est`)

For every `Tst` with `T < Tst`, `ofReal Tst < T_max` and every extension cutoff `ζ` (`IsCompCutoff`), there is `N₀`
such that for all `N ≥ N₀` the comparison flows exist: `∃ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ`. The binders are
those of the frozen `lem_est`; the body is the bytes of C2a's first conjunct with `N₀` chosen before `χ, H, bst, φ`
(LE-21 takes the maximum over conjuncts). Route PRD-80 (global Picard), plan Workers/A/notes/LE8I_PLAN.txt.
- `Tst < 0` (QB N2): `Icc 0 Tst = ∅`, every clause of `IsCompFlow` is vacuous (`Ψ = id`, `N₀ = 0`).
- `0 ≤ Tst`: reference package 2b (`pic_ref_pack`), the start point `F0 r = E (clampT Tst r)` in the class from 2j
  (`LemEstRefC2.ref_field_U`, AH), bump bounds of `f₀`, self-force bounds (`picSelf_ev`, LE-6 via `cutoffSelf_small`,
  `cutoffSelf_lip_small`, `cutoffSelf_iter_bound` at `k = 2, 3`), grid weights `≥ 0` with sum one eventually,
  and the global Picard solution 2i (`pic_global`).
- Constants (C-2), in this order: `AE, Af, Rf, ℓ` (2b); `A₂, A₃` (2j); `H₁, H₂, H₃, Af0` (f₀); `σ₂, σ₃` and the
  sequence `σS N → 0` (self-forces, independent of `N` except `σS`); `C = C(AE, Tst)` (2i); `a₂, a₃`; `b`; then `N₀`
  (smallness of `σS N`). No constant depends on `N ≥ N₀` except `σ = σS N`.
- `q = 0` needs no separate case: the hypotheses `hgrid` are passed unchanged to LE-6 and the weight lemma.
2j is AH's `LemEstRefC2.ref_field_U` (86a4c867, byte-fit to 2J_HANDOFF 464e5df6); the export is unconditional.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicExp

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstPicClass
  KineticRiesz.Impl.LaneA.LemEstPicInv KineticRiesz.Impl.LaneA.LemEstPicGlob

section Norms

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_d2_eq (g : X → Y) (x : X) : ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

end Norms

variable {d : ℕ}

noncomputable local instance instNACGE₂ : NormedAddCommGroup (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNSE₂ : NormedSpace ℝ (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACGE₃ :
    NormedAddCommGroup (Pos d →L[ℝ] Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNSE₃ : NormedSpace ℝ (Pos d →L[ℝ] Pos d →L[ℝ] Pos d →L[ℝ] Pos d) :=
  inferInstance

theorem norm_d3_eq (g : Pos d → Pos d) (x : Pos d) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ = ‖iteratedFDeriv ℝ 3 g x‖ := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one]

/-- **Self-force package.** Bounds of `ζ S_i` (`S_i = selfForce s q hq N (side N i)`) in the form `PicSelf`, for all
large `N`, with `σS N → 0` and `σ₂, σ₃` independent of `N`. -/
theorem picSelf_ev {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {Tst : ℝ}
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (p : ℕ) (eo : ℝ) (β η lam A A' A'' R θ : ℝ)
    (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧ ∃ m, IsGridFamily q β η lam nG m side) :
    ∃ σS : ℕ → ℝ, Tendsto σS atTop (𝓝 0) ∧ (∀ N, 0 ≤ σS N) ∧ ∃ σ₂ σ₃ : ℝ, ∀ᶠ N in atTop,
      PicSelf ζ (fun i : Fin (nG N) => selfForce s q hq N (side N i)) (σS N) σ₂ σ₃ := by
  obtain ⟨e, he, he0, hev0⟩ := LemEstCloseEv.cutoffSelf_small hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid
  obtain ⟨a, ha, ha0, hev1⟩ := LemEstC1Ev.cutoffSelf_lip_small hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid
  obtain ⟨C₂, hC₂, hev2⟩ :=
    LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid 2
  obtain ⟨C₃, hC₃, hev3⟩ :=
    LemEstC2Field.cutoffSelf_iter_bound hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid 3
  refine ⟨fun N => max (e N) (a N), by simpa using he.max ha, fun N => le_max_of_le_left (he0 N), C₂, C₃, ?_⟩
  filter_upwards [hev0, hev1, hev2, hev3] with N h0 h1 h2 h3
  have hc : ∀ i : Fin (nG N), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ζ x • selfForce s q hq N (side N i) x) :=
    fun i => LemEstForce.contDiff_cutoffSelf s q hq hζ N (side N i)
  refine ⟨fun i => (hc i).of_le (by simp), le_max_of_le_left (he0 N), hC₂, hC₃,
    fun i x => (h0 i x).trans (le_max_left _ _), fun i x => ?_, fun i x => ?_, fun i x x' => ?_⟩
  · refine norm_fderiv_le_of_lip' (𝕜 := ℝ) (le_max_of_le_left (he0 N)) (Eventually.of_forall fun y => ?_)
    exact (h1 i y x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [norm_d2_eq]
    exact h2 i x
  · refine LemEstPicOrder2.lip_of_d2 ((hc i).fderiv_right (m := 2) (by simp)) (fun z => ?_) x x'
    rw [norm_d3_eq]
    exact h3 i z

/-- **Start point.** The clamped reference field is in the class, given the 2j output. -/
theorem F0_mem {Tst σ a₂ a₃ b A₂ A₃ : ℝ} (hT : 0 ≤ Tst) {E : ℝ → Pos d → Pos d} (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (hA₂0 : 0 ≤ A₂) (hA₃0 : 0 ≤ A₃) (hA₂ : A₂ ≤ a₂) (hA₃ : A₃ ≤ a₃)
    (hc2 : ∀ t ∈ Icc (0 : ℝ) Tst, ContDiff ℝ 2 (E t))
    (hd2 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖fderiv ℝ (fderiv ℝ (E t)) x‖ ≤ A₂)
    (hd3 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x',
      ‖fderiv ℝ (fderiv ℝ (E t)) x - fderiv ℝ (fderiv ℝ (E t)) x'‖ ≤ A₃ * ‖x - x'‖)
    (hcont : ContinuousOn (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 Tst ×ˢ univ)) :
    InPicClass Tst E σ a₂ a₃ b (fun r => E (clampT Tst r)) := by
  have he : ∀ t ∈ Icc (0 : ℝ) Tst, 1 ≤ Real.exp (b * t) := fun t ht =>
    Real.one_le_exp (mul_nonneg hb ht.1)
  have he2 : ∀ t ∈ Icc (0 : ℝ) Tst, 1 ≤ Real.exp (2 * b * t) := fun t ht =>
    Real.one_le_exp (mul_nonneg (by linarith) ht.1)
  refine ⟨fun r => ?_, fun r => hc2 _ (clampT_mem hT r), fun t ht x => ?_, fun t ht x x' => ?_,
    fun t ht x => ?_, fun t ht x x' => ?_, ?_⟩
  · show E (clampT Tst r) = E (clampT Tst (clampT Tst r))
    rw [clampT_of_mem (clampT_mem hT r)]
  · show ‖E (clampT Tst t) x - E t x‖ ≤ σ * Real.exp (b * t)
    rw [clampT_of_mem ht, sub_self, norm_zero]
    exact mul_nonneg hσ (Real.exp_pos _).le
  · show ‖(E (clampT Tst t) x - E t x) - (E (clampT Tst t) x' - E t x')‖ ≤ σ * Real.exp (b * t) * ‖x - x'‖
    rw [clampT_of_mem ht, sub_self, sub_self, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hσ (Real.exp_pos _).le) (norm_nonneg _)
  · show ‖fderiv ℝ (fderiv ℝ (E (clampT Tst t))) x‖ ≤ a₂ * Real.exp (b * t)
    rw [clampT_of_mem ht]
    calc ‖fderiv ℝ (fderiv ℝ (E t)) x‖ ≤ A₂ := hd2 t ht x
      _ ≤ a₂ * 1 := by linarith
      _ ≤ a₂ * Real.exp (b * t) := mul_le_mul_of_nonneg_left (he t ht) (hA₂0.trans hA₂)
  · show ‖fderiv ℝ (fderiv ℝ (E (clampT Tst t))) x - fderiv ℝ (fderiv ℝ (E (clampT Tst t))) x'‖ ≤
      a₃ * Real.exp (2 * b * t) * ‖x - x'‖
    rw [clampT_of_mem ht]
    refine (hd3 t ht x x').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc A₃ ≤ a₃ * 1 := by linarith
      _ ≤ a₃ * Real.exp (2 * b * t) := mul_le_mul_of_nonneg_left (he2 t ht) (hA₃0.trans hA₃)
  · refine hcont.congr fun p hp => ?_
    show E (clampT Tst p.1) p.2 = E p.1 p.2
    rw [clampT_of_mem (mem_prod.1 hp).1]

/-- Grid weights are nonnegative, so `∑ |ω| = ∑ ω`. -/
theorem sum_abs_gridWeight {q n : ℕ} (N : ℕ) (side : Fin n → Fin q → ℕ) :
    (∑ j, |gridWeight N side j|) = ∑ j, gridWeight N side j := by
  refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
  rw [gridWeight_eq]
  positivity

/-- **LE-8i for `0 ≤ Tst`.** -/
theorem exists_flow_nonneg {q : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs : s < (d : ℝ) - 1) {hq : 2 * q ≤ d} (p : ℕ) (eo β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ)
    (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧ ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) {f₀ : Phase d → ℝ} {cb : ℝ} {h : Phase d → ℝ}
    (hbump : BumpWith q hq cb h f₀) {Tst : ℝ} (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT0 : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ := by
  have hd1 : 1 ≤ d := by omega
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := id hζ
  -- (1) reference constants (2b)
  obtain ⟨ft, AE, Af, Rf, hAE, hAf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
    LemEstPicRef.pic_ref_pack hd hs0 hs hbump hTst hT0 hΦ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.exp ((1 + AE) * Tst) := ⟨_, rfl⟩
  rw [← hℓ] at r15 r16
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ (Real.exp_pos _).le
  have hR : PicRef s f₀ Tst Φ (fun t => rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) ft AE AE Af Af Af Rf
      ℓ ℓ :=
    ⟨hAE, hAf, hℓ0, hℓ0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
  -- (2) the 2j output
  obtain ⟨A₂, A₃, hA₂0, hA₃0, hEc2, hEd2, hEd3, hEcont⟩ :=
    KineticRiesz.Impl.LaneAH.LemEstRefC2.ref_field_U hd hs0 hs hbump hTst hT0 hΦ
  -- (3) data of `f₀`
  obtain ⟨hf₀2, H₁, H₂, hH₁, hH₂, hf1, hf2⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨H₃, hH₃, hf3⟩ := LemEstPicOrder2.bump_C3_lip hbump
  have hf₀0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  obtain ⟨Af0, hAf0⟩ := (LaneA.bumpWith_hasCompactSupport hbump).exists_bound_of_continuous hf₀2.continuous
  have hAf0' : ∀ z, |f₀ z| ≤ Af0 := fun z => by rw [← Real.norm_eq_abs]; exact hAf0 z
  have hΛ : LipschitzWith (Real.toNNReal H₁) f₀ :=
    lipschitzWith_of_nnnorm_fderiv_le (hf₀2.differentiable (by norm_num)) fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hH₁]; exact hf1 z
  -- (4) self-forces
  obtain ⟨σS, hσS, hσS0, σ₂, σ₃, hSev⟩ := picSelf_ev hs0 hζ p eo β η lam A A' A'' R θ nG side hgrid
  -- (5) weights
  have hWev := LemEstCloseEv.gridWeight_sum_ev (fun hq0 => (hgrid hq0).2) hgrid0
  -- (6) constants, in the order of C-2
  obtain ⟨C, hC0, hglob⟩ := pic_global hd1 hs0 hsd hT0 hAE
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : ℝ, ℓ' = Real.exp (max 1 (1 + AE + 1) * Tst) := ⟨_, rfl⟩
  obtain ⟨fc0, hfc0⟩ : ∃ x : ℝ, x = fieldConst d s (Rf + 1) := ⟨_, rfl⟩
  obtain ⟨fc1, hfc1⟩ : ∃ x : ℝ, x = fieldConst d s (Rf + 1 + 1) := ⟨_, rfl⟩
  obtain ⟨eG, heG⟩ : ∃ x : ℝ, x = Real.exp ((1 + (1 + AE + 1)) * Tst) := ⟨_, rfl⟩
  have hℓ'0 : 0 ≤ ℓ' := hℓ' ▸ (Real.exp_pos _).le
  have hfc00 : 0 ≤ fc0 := hfc0 ▸ fieldConst_nonneg hsd _
  have hfc10 : 0 ≤ fc1 := hfc1 ▸ fieldConst_nonneg hsd _
  obtain ⟨Kc, hKc⟩ : ∃ x : ℝ, x = (2 * ℓ * (1 + AE) * ℓ * Af + 2 * Af) * fc1 + 2 * Af * fc0 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ x : ℝ, x = A₂ + H₂ * ℓ' * ℓ' * fc0 + 1 := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ x : ℝ, x = A₃ + H₃ * ℓ' ^ 3 * fc1 + 2 * (H₂ * ℓ' * ℓ') * fc0 + 3 := ⟨_, rfl⟩
  have hP2 : 0 ≤ H₂ * ℓ' * ℓ' * fc0 := mul_nonneg (mul_nonneg (mul_nonneg hH₂ hℓ'0) hℓ'0) hfc00
  have hP3 : 0 ≤ H₃ * ℓ' ^ 3 * fc1 := mul_nonneg (mul_nonneg hH₃ (pow_nonneg hℓ'0 3)) hfc10
  have hA₂a : A₂ ≤ a₂ := by rw [ha₂]; linarith
  have hA₃a : A₃ ≤ a₃ := by rw [ha₃]; linarith
  have ha₂0 : 0 ≤ a₂ := hA₂0.trans hA₂a
  have ha₃0 : 0 ≤ a₃ := hA₃0.trans hA₃a
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = H₁ * C * (σ₂ + a₂) * fc0 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x = 3 * H₂ * ℓ' * C * (σ₂ + a₂) * fc1 := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ x : ℝ, x = H₁ * C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) * fc1 := ⟨_, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ x : ℝ, x = H₁ * fc0 * eG := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = 3 + 2 * AE + 2 * |Kc| + 2 * |X1| + |X2| + |X3| + |X5| + 1 := ⟨_, rfl⟩
  have hKa := abs_nonneg Kc
  have h1a := abs_nonneg X1
  have h2a := abs_nonneg X2
  have h3a := abs_nonneg X3
  have h5a := abs_nonneg X5
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb3 : 3 + AE + AE ≤ b := by rw [hb]; linarith
  have hbK : 2 * Kc ≤ b - (2 + AE + AE) := by rw [hb]; linarith [le_abs_self Kc]
  have hb1 : 2 * X1 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X1])
  have hb1' : X1 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X1])
  have hb2 : X2 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X2])
  have hbX3 : X3 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X3])
  have hb5 : X5 < b := by rw [hb]; linarith [le_abs_self X5]
  -- the order-2 and order-(2,1) conditions of 2i, with `∑ |ω| = 1`
  have hcond2 : 1 * ((H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * Real.exp (max 1 (1 + AE + 1) * Tst) +
      H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₂ := by
    rw [← hℓ', ← hfc0]
    have e : 1 * ((H₂ * ℓ' * ℓ' + H₁ * (C * (σ₂ + a₂) / b)) * fc0) = H₂ * ℓ' * ℓ' * fc0 + X1 / b := by
      rw [hX1]; ring
    rw [e, ha₂]
    linarith
  have hcond3 : 1 * ((H₃ * Real.exp (max 1 (1 + AE + 1) * Tst) ^ 3 +
          3 * H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fieldConst d s (Rf + 1 + 1) +
        2 * (H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * Real.exp (max 1 (1 + AE + 1) * Tst) +
          H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₃ := by
    rw [← hℓ', ← hfc1, ← hfc0]
    have e : 1 * ((H₃ * ℓ' ^ 3 + 3 * H₂ * ℓ' * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fc1 +
        2 * (H₂ * ℓ' * ℓ' + H₁ * (C * (σ₂ + a₂) / b)) * fc0) =
        H₃ * ℓ' ^ 3 * fc1 + 2 * (H₂ * ℓ' * ℓ') * fc0 + X2 / b + X3 / b + 2 * X1 / b := by
      rw [hX1, hX2, hX3]; ring
    rw [e, ha₃]
    linarith
  have hcondΛ : 1 * (((Real.toNNReal H₁ : ℝ≥0) : ℝ) * fieldConst d s (Rf + 1)) *
      Real.exp ((1 + (1 + AE + 1)) * Tst) < b := by
    rw [← hfc0, ← heG, Real.coe_toNNReal _ hH₁, one_mul, ← hX5]
    exact hb5
  -- smallness of `σS N` (the last choice, `N₀`)
  have hl1 : Tendsto (fun N => (σS N + σS N) * Real.exp (b * Tst)) atTop
      (𝓝 ((0 + 0) * Real.exp (b * Tst))) := (hσS.add hσS).mul_const _
  rw [show ((0 : ℝ) + 0) * Real.exp (b * Tst) = 0 by ring] at hl1
  have hl2 : Tendsto (fun N => ℓ * ((1 + AE) * ℓ * (σS N + σS N) * Real.exp (b * Tst))) atTop
      (𝓝 (ℓ * ((1 + AE) * ℓ * (0 + 0) * Real.exp (b * Tst)))) :=
    (((hσS.add hσS).const_mul ((1 + AE) * ℓ)).mul_const _).const_mul ℓ
  rw [show ℓ * ((1 + AE) * ℓ * ((0 : ℝ) + 0) * Real.exp (b * Tst)) = 0 by ring] at hl2
  have hev : ∀ᶠ N in atTop,
      PicSelf ζ (fun i : Fin (nG N) => selfForce s q hq N (side N i)) (σS N) σ₂ σ₃ ∧
      (∑ j, gridWeight N (side N) j = 1) ∧ σS N < 1 ∧
      (σS N + σS N) * Real.exp (b * Tst) < 1 ∧
      ℓ * ((1 + AE) * ℓ * (σS N + σS N) * Real.exp (b * Tst)) < 1 / 2 :=
    hSev.and (hWev.and ((hσS.eventually (gt_mem_nhds zero_lt_one)).and
      ((hl1.eventually (gt_mem_nhds zero_lt_one)).and (hl2.eventually (gt_mem_nhds one_half_pos)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hSf, hW, hσ1, hsm1, hsm2⟩ := hN₀ N hN
  have hWa : (∑ j, |gridWeight N (side N) j|) = 1 := (sum_abs_gridWeight N (side N)).trans hW
  have hσ0 := hσS0 N
  have hF0 := F0_mem (σ := σS N) (a₂ := a₂) (a₃ := a₃) (b := b) hT0 hσ0 hb0.le hA₂0 hA₃0 hA₂a hA₃a hEc2 hEd2
    hEd3 hEcont
  have hclose : (∑ j, |gridWeight N (side N) j|) * ((2 * ℓ * (1 + AE) * ℓ * Af + 2 * Af) *
      fieldConst d s (Rf + 1 + 1) + 2 * Af * fieldConst d s (Rf + 1)) * (σS N + σS N) ≤
      σS N * (b - (2 + AE + AE)) := by
    rw [hWa, ← hfc1, ← hfc0, ← hKc]
    calc 1 * Kc * (σS N + σS N) = σS N * (2 * Kc) := by ring
      _ ≤ σS N * (b - (2 + AE + AE)) := mul_le_mul_of_nonneg_left hbK hσ0
  obtain ⟨Ψ, hid, hcomp, hcont, hode, hreg⟩ := hglob (gridWeight N (side N)) hR hSf hf₀2 hf₀0 hf1 hf2 hH₃ hf3
    hΛ hAf0' hW hσ0 ha₂0 ha₃0 hσ1.le hb3 hsm1.le hsm2.le hclose (by rw [hWa]; exact hcond2)
    (by rw [hWa]; exact hcond3) (by rw [hWa]; exact hcondΛ) hF0
  exact ⟨Ψ, ⟨hid, hcomp, hcont, hode, hreg⟩⟩

/-- **LE-8i.** The conjunct C2a of the frozen `lem_est` (first part: existence of the comparison
flows), on the frozen binders, with `N₀` before `N` and independent of `χ, H, bst, φ`. -/
theorem lemEst_exists (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) := by
  intro Tst _ hTst ζ hζ
  rcases lt_or_ge Tst 0 with hneg | hT0
  · -- QB N2: `Icc 0 Tst = ∅`, every clause is vacuous
    have hE : ∀ t : ℝ, t ∉ Icc (0 : ℝ) Tst := fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hneg)
    exact ⟨0, fun N _ => ⟨fun _ _ _ => id, fun i t ht => absurd ht (hE t), fun i t ht => absurd ht (hE t),
      fun i t ht => absurd ht (hE t), fun i z t ht => absurd ht (hE t), 0, 0, fun i t ht => absurd ht (hE t)⟩⟩
  · exact exists_flow_nonneg hd hs0 hs (d - q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
      hbump hTst hT0 hζ

end KineticRiesz.Impl.LaneA.LemEstPicExp
