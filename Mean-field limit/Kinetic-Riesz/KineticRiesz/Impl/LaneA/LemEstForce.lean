module

public import KineticRiesz.Impl.LaneA.ThClassSelf
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.GridWeight

/-!
# lem:est LE-9a, part 1 (author A): the force field of eq:multi is uniformly Lipschitz and bounded

For every comparison flow `Ψ` in the class `IsCompFlow` (l.3986-4004), the force of species `i` at time `u`,
`E_{i,u}(x) = ζ(x) S_i(x) + F_u(x)`, is Lipschitz and bounded with constants independent of `i` and of
`u ∈ [0, T_*]`. This is the input of the Liouville and Gronwall arguments of LE-9a/LE-9b
(`IntFlow.measurePreserving_core`, `IntFlow.integral_gronwall`).

- `ζ S_i` is `C^∞` with compact support: `S_i` is smooth wherever all plane radii are positive
  (`x - O_α x ≠ 0` for `α ≠ 0`, by `ThClass.norm_sub_rot_sq`), and `ζ` vanishes near the axes (`IsCompCutoff`).
- `F_u`: the densities `μ_{j,u}` are `B`-bounded, `B`-Lipschitz and supported in `‖z‖ ≤ R` by
  `IsCompFlow.regular`; then F's staged `compField_bound_lipschitz` (LE-11a) applies.

The angle positivity `cos θ_ℓ < 1` for `0 < α_ℓ < side_ℓ` follows F's draft SelfPair (bcdebe41,
`rotDefect_gridAngle_pos`), re-proved here.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstForce

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d : ℕ}

theorem one_sub_cos_gridAngle_pos {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) {ℓ : Fin q}
    (hℓ : (α ℓ).val ≠ 0) : 0 < 1 - Real.cos (gridAngle α ℓ) := by
  have hlt := (α ℓ).2
  have hM : (0 : ℝ) < side ℓ := by exact_mod_cast (show 0 < side ℓ by omega)
  have hθ0 : 0 < gridAngle α ℓ := by
    simp only [gridAngle]
    have : (0 : ℝ) < (α ℓ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hℓ
    positivity
  have hθ1 : gridAngle α ℓ < 2 * Real.pi := by
    simp only [gridAngle]
    rw [div_lt_iff₀ hM]
    have : ((α ℓ : ℕ) : ℝ) < side ℓ := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  have hc : Real.cos (gridAngle α ℓ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ1).1 h
    linarith
  linarith

/-- `x - O_α x ≠ 0` for `α ≠ 0` when all plane radii of `x` are positive. -/
theorem sub_rot_ne_zero (q : ℕ) (hq : 2 * q ≤ d) {side : Fin q → ℕ} {α : GridIdx side}
    (hα : α ∈ nzIdx side) {x : Pos d} (hx : ∀ j, 0 < planeRadius q hq j x) :
    x - planeRotation q hq (gridAngle α) x ≠ 0 := by
  simp only [nzIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hα
  obtain ⟨ℓ, hℓ⟩ := hα
  intro h0
  have h := norm_sub_rot_sq q hq (gridAngle α) x
  rw [h0, norm_zero] at h
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (1 - Real.cos (gridAngle α j)) * rsq q hq j x := fun j _ =>
    mul_nonneg (by linarith [Real.cos_le_one (gridAngle α j)]) (rsq_nonneg q hq j x)
  have hpos : 0 < (1 - Real.cos (gridAngle α ℓ)) * rsq q hq ℓ x := by
    rw [rsq_eq_planeRadius_sq]
    exact mul_pos (one_sub_cos_gridAngle_pos α hℓ) (pow_pos (hx ℓ) 2)
  have := Finset.single_le_sum hnn (Finset.mem_univ ℓ)
  nlinarith

/-- `S_i` is smooth wherever all plane radii are positive. -/
theorem contDiffAt_selfForce (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin q → ℕ)
    {x : Pos d} (hx : ∀ j, 0 < planeRadius q hq j x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (selfForce s q hq N side) x := by
  have hfun : selfForce s q hq N side = fun y => (N : ℝ)⁻¹ •
      ∑ α ∈ nzIdx side, rieszForce s (y - planeRotation q hq (gridAngle α) y) := rfl
  rw [hfun]
  refine ContDiffAt.const_smul _ (ContDiffAt.sum fun α hα => ?_)
  have h1 : ContDiffAt ℝ n (rieszForce s) (x - planeRotation q hq (gridAngle α) x) :=
    contDiffAt_rieszForce s (sub_rot_ne_zero q hq hα hx)
  have h2 : ContDiffAt ℝ n (fun y : Pos d => y - planeRotation q hq (gridAngle α) y) x :=
    (contDiff_id.sub (rotCLM q hq (gridAngle α)).contDiff).contDiffAt
  exact h1.comp (f := fun y : Pos d => y - planeRotation q hq (gridAngle α) y) x h2

/-- `ζ S_i` is `C^∞` (the cutoff vanishes near the axes). -/
theorem contDiff_cutoffSelf (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} {Tst : ℝ}
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (N : ℕ) (side : Fin q → ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ζ x • selfForce s q hq N side x) := by
  obtain ⟨hζs, -, -, ⟨δ, hδ, hζ0⟩, -⟩ := hζ
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ∀ j, 0 < planeRadius q hq j x
  · exact hζs.contDiffAt.smul (contDiffAt_selfForce s q hq N side hx)
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    have hopen : IsOpen {y : Pos d | planeRadius q hq j y < δ} :=
      isOpen_lt (continuous_planeRadius q hq j) continuous_const
    have hmem : x ∈ {y : Pos d | planeRadius q hq j y < δ} := by
      show planeRadius q hq j x < δ; linarith
    have hev : (fun y => ζ y • selfForce s q hq N side y) =ᶠ[𝓝 x] fun _ => (0 : Pos d) := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      rw [hζ0 y ⟨j, hy⟩, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem hasCompactSupport_cutoffSelf (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} {Tst : ℝ}
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (N : ℕ) (side : Fin q → ℕ) :
    HasCompactSupport (fun x => ζ x • selfForce s q hq N side x) :=
  hζ.2.2.1.smul_right

/-- `ζ S_i` is bounded and Lipschitz. -/
theorem cutoffSelf_bound_lipschitz (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} {Tst : ℝ}
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (N : ℕ) (side : Fin q → ℕ) :
    ∃ L : ℝ≥0, ∃ B : ℝ, LipschitzWith L (fun x => ζ x • selfForce s q hq N side x) ∧
      ∀ x, ‖ζ x • selfForce s q hq N side x‖ ≤ B := by
  have hc := contDiff_cutoffSelf s q hq hζ N side
  have hk := hasCompactSupport_cutoffSelf s q hq hζ N side
  obtain ⟨L, hL⟩ := hc.lipschitzWith_of_hasCompactSupport hk (by simp)
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hc.continuous
  exact ⟨L, B, hL, hB⟩

/-- The densities of a comparison flow are uniformly bounded, Lipschitz and supported in a ball. -/
theorem compDens_bound_lipschitz {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ B R : ℝ, ∀ u ∈ Icc (0 : ℝ) Tst, (∀ j y, |compDens f₀ Ψ j u y| ≤ B) ∧
      (∀ j, LipschitzWith B.toNNReal (compDens f₀ Ψ j u)) ∧
      (∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ R) := by
  obtain ⟨B, R, hreg⟩ := hΨ.regular
  refine ⟨B, R, fun u hu => ⟨fun j y => ?_, fun j => ?_, fun j y hy => (hreg j u hu).2.2 y hy⟩⟩
  · have := (hreg j u hu).2.1 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · obtain ⟨hcd, hbd, -⟩ := hreg j u hu
    refine lipschitzWith_of_nnnorm_fderiv_le (hcd.differentiable (by norm_num)) fun y => ?_
    have := hbd 1 (by norm_num) y
    rw [norm_iteratedFDeriv_one] at this
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact this.trans (le_max_left _ _)

/-- **LE-9a (1).** The force `E_{i,u} = ζ S_i + F_u` of eq:multi is Lipschitz and bounded, uniformly in
the species `i` and in `u ∈ [0, T_*]`. -/
theorem compForce_bound_lipschitz (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ}
    {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∃ L : ℝ≥0, ∃ B : ℝ, ∀ i, ∀ u ∈ Icc (0 : ℝ) Tst,
      LipschitzWith L (fun x => ζ x • selfForce s q hq N (side i) x +
        compField s f₀ (gridWeight N side) Ψ u x) ∧
      ∀ x, ‖ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x‖ ≤ B := by
  choose Ls Bs hLs hBs using fun i => cutoffSelf_bound_lipschitz s q hq hζ N (side i)
  obtain ⟨A, R, hdens⟩ := compDens_bound_lipschitz hΨ
  set W : ℝ := ∑ j, |gridWeight N side j| with hW
  set Lf : ℝ≥0 := Real.toNNReal (max (W * (A.toNNReal * fieldConst d s (R + 1)))
    (2 * (W * (A * fieldConst d s R)))) with hLf
  set Bf : ℝ := W * (A * fieldConst d s R) with hBf
  refine ⟨(∑ i, Ls i) + Lf, (∑ i, |Bs i|) + Bf, fun i u hu => ?_⟩
  obtain ⟨hA, hL, hR⟩ := hdens u hu
  obtain ⟨hFb, hFL⟩ := compField_bound_lipschitz hd hs0 hsd f₀ (gridWeight N side) Ψ u hA hL hR
  have hLi : Ls i ≤ ∑ i, Ls i :=
    Finset.single_le_sum (f := Ls) (fun _ _ => zero_le) (Finset.mem_univ i)
  have hBi : Bs i ≤ ∑ i, |Bs i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |Bs i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨((hLs i).weaken hLi).add hFL, fun x => ?_⟩
  refine (norm_add_le _ _).trans ?_
  have := hBs i x
  have := hFb x
  linarith

end KineticRiesz.Impl.LaneA.LemEstForce
