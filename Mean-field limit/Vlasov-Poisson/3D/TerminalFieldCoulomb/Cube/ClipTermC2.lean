import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Potential.KernelBounds
import TerminalFieldCoulomb.Hierarchy.LqFluxMeas

/-!
# `C²` regularity of the clip compensator `clipTerm` in the positions (A57 item 2; the corresponding source passage, the corresponding source passage)

For fixed `s` the map `x ↦ cᵢ(s, x) = c_{b(s)}((K_a * μ^x)(xᵢ) - E(s, xᵢ))` is `C²` with bounds on
the first and second derivative that depend only on `ψ, ξ, a, N`, the bounds `B₁, B₂` on `DE, D²E`,
and two-sided bounds `β₀ ≤ b(s) ≤ β₁` (`clipTerm_C2`). Joint continuity of `(σ, y) ↦ clipTerm` is the
registered `continuous_clipTerm_joint` (re-exported as `continuous_clipTerm_pair`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Generic

variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composition with a continuous linear map on the right. -/
theorem norm_iteratedFDeriv_comp_clm_right_le (g : G →L[ℝ] E) {f : E → F} (hf : ContDiff ℝ 2 f)
    (x : G) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * ‖g‖ ^ i := by
  rw [g.iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

theorem norm_iteratedFDeriv_two_eq {f : E → F} {x : E} :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
  rw [norm_iteratedFDeriv_one] at this
  exact this.symm

end Generic

section Clip

variable {ξ : ℝ → ℝ}

theorem exists_bound_iteratedFDeriv_clip_one (hξ : IsClipProfile ξ) (k : ℕ) :
    ∃ M : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (clip ξ 1) y‖ ≤ M :=
  ((contDiff_clip_one hξ).continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    ((hasCompactSupport_clip_one hξ).iteratedFDeriv k)

/-- Scaling: `‖D^k c_β‖ ≤ β · M_k · β⁻ᵏ` for `k ≤ 2`. -/
theorem norm_iteratedFDeriv_clip_le (hξ : IsClipProfile ξ) {β : ℝ} (hβ : 0 < β) {k : ℕ}
    (hk : k ≤ 2) {M : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ k (clip ξ 1) y‖ ≤ M) (y : Space) :
    ‖iteratedFDeriv ℝ k (clip ξ β) y‖ ≤ β * M * (β⁻¹) ^ k := by
  have hc : ContDiff ℝ 2 (clip ξ 1) := (contDiff_clip_one hξ).of_le (by norm_num)
  have e : clip ξ β = (fun z => β • clip ξ 1 z) ∘
      ((β⁻¹ • ContinuousLinearMap.id ℝ Space : Space →L[ℝ] Space)) := by
    funext z
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    exact clip_scale β hβ z
  have hf : ContDiff ℝ 2 (fun z => β • clip ξ 1 z) := hc.const_smul β
  have hg : ‖(β⁻¹ • ContinuousLinearMap.id ℝ Space : Space →L[ℝ] Space)‖ ≤ β⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hβ.le) fun v => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hβ.le]
    exact le_rfl
  rw [e]
  refine (norm_iteratedFDeriv_comp_clm_right_le _ hf y hk).trans ?_
  have h1 : ‖iteratedFDeriv ℝ k (fun z => β • clip ξ 1 z)
      ((β⁻¹ • ContinuousLinearMap.id ℝ Space : Space →L[ℝ] Space) y)‖ ≤ β * M := by
    rw [iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by exact_mod_cast hk)), norm_smul,
      Real.norm_of_nonneg hβ.le]
    exact mul_le_mul_of_nonneg_left (hM _) hβ.le
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hg k) (by positivity)
    ((norm_nonneg _).trans h1)

end Clip

section Clip2

variable {ξ : ℝ → ℝ}

/-- Uniform `C²` bounds of the clip `c_β` for `β ∈ [β₀, β₁]`. -/
theorem exists_uniform_bound_clip (hξ : IsClipProfile ξ) {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ β : ℝ, β₀ ≤ β → β ≤ β₁ → ∀ k : ℕ, k ≤ 2 → ∀ y : Space,
      ‖iteratedFDeriv ℝ k (clip ξ β) y‖ ≤ Cc := by
  obtain ⟨M0, hM0⟩ := exists_bound_iteratedFDeriv_clip_one hξ 0
  obtain ⟨M1, hM1⟩ := exists_bound_iteratedFDeriv_clip_one hξ 1
  obtain ⟨M2, hM2⟩ := exists_bound_iteratedFDeriv_clip_one hξ 2
  refine ⟨|β₁| * |M0| + |M1| + |M2| * β₀⁻¹, by positivity, fun β h0 h1 k hk y => ?_⟩
  have hβ : 0 < β := hβ₀.trans_le h0
  have p1 : 0 ≤ |β₁| * |M0| := by positivity
  have p2 : 0 ≤ |M1| := abs_nonneg _
  have p3 : 0 ≤ |M2| * β₀⁻¹ := by positivity
  interval_cases k
  · have := norm_iteratedFDeriv_clip_le hξ hβ (k := 0) (by norm_num) hM0 y
    simp only [pow_zero, mul_one] at this
    have hb : β * M0 ≤ |β₁| * |M0| :=
      calc β * M0 ≤ β * |M0| := mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
        _ ≤ β₁ * |M0| := by gcongr
        _ ≤ |β₁| * |M0| := by gcongr; exact le_abs_self _
    linarith
  · have := norm_iteratedFDeriv_clip_le hξ hβ (k := 1) (by norm_num) hM1 y
    have e : β * M1 * β⁻¹ ^ 1 = M1 := by field_simp
    rw [e] at this
    linarith [le_abs_self M1]
  · have := norm_iteratedFDeriv_clip_le hξ hβ (k := 2) (by norm_num) hM2 y
    have e : β * M2 * β⁻¹ ^ 2 = M2 * β⁻¹ := by field_simp
    rw [e] at this
    have h3 : M2 * β⁻¹ ≤ |M2| * β₀⁻¹ :=
      calc M2 * β⁻¹ ≤ |M2| * β⁻¹ := by gcongr; exact le_abs_self _
        _ ≤ |M2| * β₀⁻¹ := by gcongr
    linarith

end Clip2

section Emp

variable {ψ : Space → ℝ}

theorem norm_projSub_le (N : ℕ) (i j : Fin N) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) j)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  simp only [sub_apply, ContinuousLinearMap.proj_apply]
  calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm x j)
    _ = 2 * ‖x‖ := by ring

/-- Bounds of order `k ≤ 2` for `x ↦ (K_a * μ^x)(xᵢ)`. -/
theorem exists_bound_iteratedFDeriv_empSmooth (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a)
    (N : ℕ) (i : Fin N) {k : ℕ} (hk : k ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Cfg N,
      ‖iteratedFDeriv ℝ k (fun x : Cfg N => empSmoothField ψ a N x (x i)) x‖ ≤ A := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth k
  set A : ℝ := C * ((a ^ (2 + k))⁻¹) * 2 ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, fun x => ?_⟩
  set δ : Fin N → (Cfg N →L[ℝ] Space) := fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) j with hδ
  have hK : ContDiff ℝ 2 (kernelSmooth ψ a) :=
    (hψ.contDiff_kernelSmooth ha).of_le (by norm_num)
  have hKk : ContDiff ℝ k (kernelSmooth ψ a) :=
    (hψ.contDiff_kernelSmooth ha).of_le (by exact_mod_cast le_top)
  have e : (fun x : Cfg N => empSmoothField ψ a N x (x i)) =
      fun x => (N : ℝ)⁻¹ • ∑ j, (kernelSmooth ψ a ∘ δ j) x := by
    funext y
    simp [empSmoothField, hδ]
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      ContDiffAt ℝ k (kernelSmooth ψ a ∘ δ j) x := fun j _ =>
    (hKk.comp (δ j).contDiff).contDiffAt
  have hcs : ContDiffAt ℝ k (fun y => ∑ j, (kernelSmooth ψ a ∘ δ j) y) x :=
    (ContDiff.sum fun j _ => hKk.comp (δ j).contDiff).contDiffAt
  rw [e, iteratedFDeriv_const_smul_apply' hcs, iteratedFDeriv_fun_sum_apply hcd]
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fin.pos i
  have hterm : ∀ j, ‖iteratedFDeriv ℝ k (kernelSmooth ψ a ∘ δ j) x‖ ≤ A := fun j => by
    refine (norm_iteratedFDeriv_comp_clm_right_le (δ j) hK x hk).trans ?_
    have h1 : ‖iteratedFDeriv ℝ k (kernelSmooth ψ a) (δ j x)‖ ≤ C * (a ^ (2 + k))⁻¹ :=
      (hC a ha _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ ha.le (le_max_right _ _) _)) hC0)
    have h2 : ‖δ j‖ ^ k ≤ 2 ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_projSub_le N i j) k
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN)]
  calc (N : ℝ)⁻¹ * ‖∑ j, iteratedFDeriv ℝ k (kernelSmooth ψ a ∘ δ j) x‖
      ≤ (N : ℝ)⁻¹ * (N * A) := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
        simp
    _ = A := by field_simp

end Emp

section Main

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **`C²` of `clipTerm` in the positions** (the corresponding source passage, the corresponding source passage): for `0 < a`, bounds `β₀ ≤ b(s) ≤ β₁` and a
field `E(s, ·) ∈ C²` with `‖DE‖ ≤ B₁`, `‖D²E‖ ≤ B₂`, the map `x ↦ cᵢ(s, x)` is `C²` with
`‖cᵢ‖ ≤ 2β₁`, `‖Dcᵢ‖ ≤ C₁`, `‖D²cᵢ‖ ≤ C₂`, where `C₁, C₂` depend only on `ψ, ξ, a, N, β₀, β₁,
B₁, B₂` (not on `b`, `s`, `i`, `E`). -/
theorem clipTerm_C2 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a)
    {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (B₁ B₂ : ℝ) (N : ℕ) :
    ∃ C₁ C₂ : ℝ, ∀ (b : ℝ → ℝ) (E : ℝ → Space → Space) (s : ℝ) (i : Fin N),
      β₀ ≤ b s → b s ≤ β₁ → ContDiff ℝ 2 (E s) → (∀ x, ‖fderiv ℝ (E s) x‖ ≤ B₁) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (E s)) x‖ ≤ B₂) →
      ContDiff ℝ 2 (fun x : Cfg N => clipTerm ψ ξ a b E N s x i) ∧
        (∀ x, ‖clipTerm ψ ξ a b E N s x i‖ ≤ 2 * β₁) ∧
        (∀ x, ‖fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N s x i) x‖ ≤ C₁) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N s x i)) x‖ ≤ C₂ := by
  obtain ⟨Cc, hCc0, hCc⟩ := exists_uniform_bound_clip hξ (β₁ := β₁) hβ₀
  have hA : ∀ (k : ℕ), k ≤ 2 → ∃ A : Fin N → ℝ, ∀ i, 0 ≤ A i ∧ ∀ x : Cfg N,
      ‖iteratedFDeriv ℝ k (fun x : Cfg N => empSmoothField ψ a N x (x i)) x‖ ≤ A i := fun k hk => by
    choose A hA0 hA using fun i => exists_bound_iteratedFDeriv_empSmooth hψ ha N i hk
    exact ⟨A, fun i => ⟨hA0 i, hA i⟩⟩
  obtain ⟨A1f, hA1⟩ := hA 1 (by norm_num)
  obtain ⟨A2f, hA2⟩ := hA 2 (by norm_num)
  set A1 : ℝ := ∑ i, A1f i with hA1d
  set A2 : ℝ := ∑ i, A2f i with hA2d
  have hA1le : ∀ i, A1f i ≤ A1 := fun i =>
    Finset.single_le_sum (f := A1f) (fun j _ => (hA1 j).1) (Finset.mem_univ i)
  have hA2le : ∀ i, A2f i ≤ A2 := fun i =>
    Finset.single_le_sum (f := A2f) (fun j _ => (hA2 j).1) (Finset.mem_univ i)
  have hA1p : 0 ≤ A1 := Finset.sum_nonneg fun j _ => (hA1 j).1
  have hA2p : 0 ≤ A2 := Finset.sum_nonneg fun j _ => (hA2 j).1
  set D : ℝ := 1 + (A1 + |B₁|) + (A2 + |B₂|) with hD
  have hD1 : 1 ≤ D := by rw [hD]; have := abs_nonneg B₁; have := abs_nonneg B₂; linarith
  refine ⟨1 * Cc * D, 2 * Cc * D ^ 2, fun b E s i h0 h1 hE hE1 hE2 => ?_⟩
  have hbpos : 0 < b s := hβ₀.trans_le h0
  set g : Cfg N → Space := fun x => empSmoothField ψ a N x (x i) - E s (x i) with hg
  set pr : Cfg N →L[ℝ] Space := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i
    with hpr
  have hpr1 : ‖pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [hpr] using norm_le_pi_norm x i
  have hAcd : ContDiff ℝ 2 (fun x : Cfg N => empSmoothField ψ a N x (x i)) :=
    contDiff_pi.1 (contDiff_empSmoothField hψ ha (n := 2) N) i
  have hEcd : ContDiff ℝ 2 (fun x : Cfg N => E s (x i)) := hE.comp pr.contDiff
  have hgcd : ContDiff ℝ 2 g := hAcd.sub hEcd
  have hEk : ∀ k : ℕ, k ≤ 2 → ∀ x : Cfg N, ‖iteratedFDeriv ℝ k (fun x : Cfg N => E s (x i)) x‖ ≤
      ‖iteratedFDeriv ℝ k (E s) (x i)‖ := fun k hk x => by
    have := norm_iteratedFDeriv_comp_clm_right_le pr hE x hk
    refine this.trans ?_
    have : ‖pr‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hpr1
    simpa [hpr] using mul_le_of_le_one_right (norm_nonneg _) this
  have hg1 : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ D ^ 1 := fun x => by
    have e := iteratedFDeriv_sub_apply (i := 1) (hAcd.contDiffAt.of_le (by norm_num))
      (hEcd.contDiffAt.of_le (by norm_num)) (x := x)
    rw [show g = (fun x : Cfg N => empSmoothField ψ a N x (x i)) - (fun x : Cfg N => E s (x i))
      from rfl, e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (hA1 i).2 x
    have h2 : ‖iteratedFDeriv ℝ 1 (fun x : Cfg N => E s (x i)) x‖ ≤ |B₁| :=
      (hEk 1 (by norm_num) x).trans (by rw [norm_iteratedFDeriv_one]; exact (hE1 _).trans (le_abs_self _))
    rw [pow_one, hD]; linarith [hA1le i, abs_nonneg B₂, abs_nonneg B₁, hA2p]
  have hg2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ D ^ 2 := fun x => by
    have e := iteratedFDeriv_sub_apply (i := 2) (hAcd.contDiffAt) (hEcd.contDiffAt) (x := x)
    have hb : ‖iteratedFDeriv ℝ 2 g x‖ ≤ D := by
      rw [show g = (fun x : Cfg N => empSmoothField ψ a N x (x i)) - (fun x : Cfg N => E s (x i))
        from rfl, e]
      refine (norm_sub_le _ _).trans ?_
      have h1 := (hA2 i).2 x
      have h2 : ‖iteratedFDeriv ℝ 2 (fun x : Cfg N => E s (x i)) x‖ ≤ |B₂| :=
        (hEk 2 le_rfl x).trans (by rw [norm_iteratedFDeriv_two_eq]; exact (hE2 _).trans (le_abs_self _))
      rw [hD]; linarith [hA2le i, abs_nonneg B₂, abs_nonneg B₁, hA1p]
    nlinarith
  have hcl : ContDiff ℝ 2 (clip ξ (b s)) := by
    unfold clip
    exact ((hξ.smooth.of_le (by norm_num)).comp
      ((contDiff_norm_sq ℝ).div_const _)).smul contDiff_id
  have hcomp : ContDiff ℝ 2 (fun x : Cfg N => clipTerm ψ ξ a b E N s x i) := hcl.comp hgcd
  have hCk : ∀ x i', i' ≤ 2 → ‖iteratedFDeriv ℝ i' (clip ξ (b s)) (g x)‖ ≤ Cc := fun x i' hi =>
    hCc _ h0 h1 i' hi _
  have hDk : ∀ i', 1 ≤ i' → i' ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i' g x‖ ≤ D ^ i' := fun i' h1' h2' x => by
    interval_cases i'
    · exact hg1 x
    · exact hg2 x
  have hn : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n (fun x : Cfg N => clipTerm ψ ξ a b E N s x i) x‖ ≤
      n.factorial * Cc * D ^ n := fun n hn x => by
    have := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := 2) (g := clip ξ (b s)) (f := g) (n := n)
      (hcl) hgcd (by exact_mod_cast hn) x (fun i' hi => hCk x i' (hi.trans hn))
      (fun i' h1' h2' => hDk i' h1' (h2'.trans hn) x)
    exact this
  refine ⟨hcomp, fun x => norm_clipTerm_le hξ hbpos E a N x i |>.trans (by linarith), fun x => ?_, fun x => ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    simpa using hn 1 (by norm_num) x
  · rw [← norm_iteratedFDeriv_two_eq]
    simpa [mul_assoc] using hn 2 le_rfl x

end Main

section Joint

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **Joint continuity of `(σ, y) ↦ clipTerm σ y.1 i`** (needed for the forward equation's `hVc`):
the registered `continuous_clipTerm_joint` at the identity time change. -/
theorem continuous_clipTerm_pair (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) {N : ℕ} (i : Fin N) :
    Continuous fun p : ℝ × PS N => clipTerm ψ ξ a b E N p.1 p.2.1 i :=
  continuous_clipTerm_joint (sc := id) hξ hψ ha hb hbpos hE continuous_id i

end Joint

end TerminalFieldCoulomb.Hierarchy
