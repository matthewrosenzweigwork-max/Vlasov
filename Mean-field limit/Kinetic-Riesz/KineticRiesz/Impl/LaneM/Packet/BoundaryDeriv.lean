module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.DirichletGreen
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # lem:packet S-C2 (`boundary_deriv_identities`): the state derivatives of the Dirichlet representation
Author: Lane M (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: Q.
Plan: Workers/H/notes/P12_P16_SPLIT.txt (S-C2; amendments 1-5). Source: l.7387-7426 (Step 1, "the map with the final position fixed").
Input: S-C1 `KineticRiesz.Impl.LaneN.Packet.dirichlet_green` (N, J PASS, staged R272); it requires the body of `greenKernel`
to be exposed (`@[expose]`, see Workers/M/QUESTIONS.txt Q3).

Statement (`boundary_deriv_identities`).  `Z, E : ℝ → Pos d → Pos d` (`Z u ξ = Z_u(ξ)`, `E u x = E_u(x)`), both jointly `C³` on
`[0,τ] × Pos d`, `Z'' = λ a(u) E_u(Z_u)` (read as in S-C1: `derivWithin` twice on `Icc 0 τ`), `Z_0 = ξ`, `Z_τ = y`, `0 < τ`,
`a` continuous on `[0,τ]`.  Then for `u ∈ [0,τ]` and every `ξ`:
* `D_ξ Z_u - (1-u/τ) I = -λ ∫_0^τ G_τ(u,v) a(v) DE_v(Z_v) D_ξ Z_v dv`  (an identity of continuous linear maps);
* `D²_ξ Z_u (h₁,h₂) = -λ ∫ G a [DE_v(Z_v) D²Z_v(h₁,h₂) + D²E_v(Z_v)(DZ_v h₁, DZ_v h₂)] dv`;
* `D³_ξ Z_u (h₁,h₂,h₃) = -λ ∫ G a [DE D³Z + D²E(D²Z(h₁,h₂), DZ h₃) + D²E(D²Z(h₁,h₃), DZ h₂)
   + D²E(D²Z(h₂,h₃), DZ h₁) + D³E(DZ h₁, DZ h₂, DZ h₃)] dv`.
`boundary_deriv_identities_conformal` is the instance `a(v) = (1-v)^(s-2)`, `0 < τ < 1`.

Proof route (PRD proposal, Workers/M/QUESTIONS.txt Q5): exact chain-rule identities `bd_chain2`, `bd_chain3`
(from `fderiv_comp`, `HasFDerivAt.clm_comp/clm_apply`, symmetry of `D²E`), and differentiation under the interval integral
`bd_iteratedFDeriv_integral_param` (adapted from the staged `LaneD.ParamInt.iteratedFDeriv_integral_param`, which needs
`C^∞` integrands and global continuity; here `C^n`, continuity on the slab `[a,b] × univ`).  Slices of a jointly `C^n` map
(`bd_slice_*`) give the joint continuity of the state derivatives.  No `FdBTop` is needed. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric intervalIntegral

namespace KineticRiesz.Impl.LaneM.Packet


section ParamInt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A continuous linear equivalence commutes with interval integrals. -/
theorem bd_map_intervalIntegral {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃L[ℝ] Y) (f : ℝ → X) (a b : ℝ) :
    L (∫ u in a..b, f u) = ∫ u in a..b, L (f u) := by
  simp only [intervalIntegral, map_sub, L.integral_comp_comm]

/-- Differentiation under a time integral on `[a,b]` (joint continuity on the slab replaces domination). -/
theorem bd_hasFDerivAt_integral_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → E → F} {a b : ℝ}
    (hd : ∀ u ∈ uIcc a b, Differentiable ℝ (G u))
    (hc : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (uIcc a b ×ˢ univ))
    (hc' : ContinuousOn (fun p : ℝ × E => fderiv ℝ (G p.1) p.2) (uIcc a b ×ˢ univ)) (z : E) :
    HasFDerivAt (fun z => ∫ u in a..b, G u z) (∫ u in a..b, fderiv ℝ (G u) z) z := by
  have hK : IsCompact (uIcc a b ×ˢ closedBall z 1) :=
    isCompact_uIcc.prod (isCompact_closedBall z 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hc'.mono (prod_mono subset_rfl (subset_univ _)))
  have hcu : ∀ x, ContinuousOn (fun u => G u x) (uIcc a b) := fun x =>
    hc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨hu, mem_univ x⟩)
  have hcu' : ContinuousOn (fun u => fderiv ℝ (G u) z) (uIcc a b) :=
    hc'.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨hu, mem_univ z⟩)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => G u x) (F' := fun x u => fderiv ℝ (G u) x) (bound := fun _ => C)
    (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x =>
      ((hcu x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcu z).intervalIntegrable)
    (((hcu').mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun u hu x hx =>
      hC (u, x) ⟨uIoc_subset_uIcc hu, ball_subset_closedBall hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun u hu x _ => ((hd u (uIoc_subset_uIcc hu)) x).hasFDerivAt)

/-- All state derivatives up to order `n` of a time integral, when the integrand is `C^n` in the state
for each time in `[a,b]` and its state derivatives of order `≤ n` are jointly continuous on the slab.
(Adapted from the staged `KineticRiesz.Impl.LaneD.ParamInt.iteratedFDeriv_integral_param`, which needs `C^∞`
integrands and global continuity.) -/
theorem bd_iteratedFDeriv_integral_param {a b : ℝ} (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : ℝ → E → F},
      (∀ u ∈ uIcc a b, ContDiff ℝ (n : ℕ) (G u)) →
      (∀ j : ℕ, j ≤ n → ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2)
        (uIcc a b ×ˢ univ)) →
      ∀ z, iteratedFDeriv ℝ n (fun z => ∫ u in a..b, G u z) z =
        ∫ u in a..b, iteratedFDeriv ℝ n (G u) z := by
  induction n with
  | zero =>
    intro F _ _ _ G _ _ z
    rw [iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
    exact bd_map_intervalIntegral (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
      (fun u => G u z) a b
  | succ n ih =>
    intro F _ _ _ G hs hc z
    have hc1 : ∀ j : ℕ, j ≤ n → ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j
        (fun y => fderiv ℝ (G p.1) y) p.2) (uIcc a b ×ˢ univ) := by
      intro j hj
      have he : ∀ (f : E → F) (y : E), iteratedFDeriv ℝ j (fun y => fderiv ℝ f y) y =
          (continuousMultilinearCurryRightEquiv' ℝ j E F) (iteratedFDeriv ℝ (j + 1) f y) := by
        intro f y
        rw [iteratedFDeriv_succ_eq_comp_right]
        simp
      simp_rw [he]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_continuousOn
        (hc (j + 1) (by omega))
    have hs1 : ∀ u ∈ uIcc a b, ContDiff ℝ (n : ℕ) (fun y => fderiv ℝ (G u) y) := fun u hu =>
      (hs u hu).fderiv_right (by exact_mod_cast le_rfl)
    have hc' : ContinuousOn (fun p : ℝ × E => fderiv ℝ (G p.1) p.2) (uIcc a b ×ˢ univ) := by
      exact ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).continuous.comp_continuousOn
        (hc1 0 (by omega))).congr
        fun p _ => by simp [iteratedFDeriv_zero_eq_comp]
    have hc0 : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (uIcc a b ×ˢ univ) := by
      exact ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
        (hc 0 (by omega))).congr
        fun p _ => by simp [iteratedFDeriv_zero_eq_comp]
    have hfd : (fun z => fderiv ℝ (fun z => ∫ u in a..b, G u z) z) =
        fun z => ∫ u in a..b, fderiv ℝ (G u) z := funext fun z =>
      (bd_hasFDerivAt_integral_param
        (fun u hu => (hs u hu).differentiable (by simp)) hc0 hc' z).fderiv
    have hG1 : ∀ u, iteratedFDeriv ℝ (n + 1) (G u) =
        (continuousMultilinearCurryRightEquiv' ℝ n E F).symm ∘
          iteratedFDeriv ℝ n (fun y => fderiv ℝ (G u) y) :=
      fun u => funext fun _ => iteratedFDeriv_succ_eq_comp_right
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, ih hs1 hc1]
    simp only [hG1, Function.comp_apply]
    exact bd_map_intervalIntegral (X := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] F))
      (Y := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F)
      (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv _ a b

end ParamInt



section Slice

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The state derivative of a slice of a jointly `C^1` function on `S ×ˢ univ` is the restriction of the
joint derivative to the state direction. -/
theorem bd_fderiv_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set ℝ}
    {F : ℝ → V → W} (hF : DifferentiableOn ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ))
    {u : ℝ} (hu : u ∈ S) (ξ : V) :
    fderiv ℝ (F u) ξ =
      (fderivWithin ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) (u, ξ)).comp
        (ContinuousLinearMap.inr ℝ ℝ V) := by
  have hι : HasFDerivAt (fun x : V => ((u, (0 : V)) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V x)
      (ContinuousLinearMap.inr ℝ ℝ V) ξ :=
    (ContinuousLinearMap.inr ℝ ℝ V).hasFDerivAt.const_add _
  have hmaps : MapsTo (fun x : V => ((u, (0 : V)) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V x)
      univ (S ×ˢ univ) := fun x _ => ⟨by simpa using hu, mem_univ _⟩
  have hg : HasFDerivWithinAt (fun p : ℝ × V => F p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) (u, ξ)) (S ×ˢ univ) (u, ξ) :=
    (hF (u, ξ) ⟨hu, mem_univ _⟩).hasFDerivWithinAt
  have hg' : HasFDerivWithinAt (fun p : ℝ × V => F p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) (u, ξ)) (S ×ˢ univ)
      (((u, (0 : V)) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V ξ) := by
    simpa using hg
  have hcomp := hg'.comp ξ hι.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at hcomp
  have hFu : F u = (fun p : ℝ × V => F p.1 p.2) ∘
      (fun x : V => ((u, (0 : V)) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V x) := by
    funext x; simp
  rw [hFu]
  exact hcomp.fderiv

/-- A function that is jointly `C^n` on `S ×ˢ univ` has `C^n` state slices at times in `S`. -/
theorem bd_slice_contDiff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set ℝ}
    {F : ℝ → V → W} {n : ℕ} (hF : ContDiffOn ℝ n (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ))
    {u : ℝ} (hu : u ∈ S) : ContDiff ℝ n (F u) := by
  have h := hF.comp_contDiff (f := fun x : V => (u, x))
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨hu, mem_univ x⟩)
  exact h

/-- Slices of a jointly `C^n` function: the state derivatives of order `≤ n` are jointly continuous
on the slab `S ×ˢ univ`.  (`S` has unique differentials, so joint derivatives are taken within the slab.) -/
theorem bd_slice_iteratedFDeriv_continuousOn {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (j : ℕ) :
    ∀ {n : ℕ}, j ≤ n → ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → V → W},
      ContDiffOn ℝ n (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) →
      ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ) := by
  induction j with
  | zero =>
    intro n _ W _ _ F hF
    have h0 : ContinuousOn (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) := hF.continuousOn
    exact ((continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp_continuousOn h0).congr
      fun p _ => by simp [iteratedFDeriv_zero_eq_comp]
  | succ j ih =>
    intro n hjn W _ _ F hF
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hUD : UniqueDiffOn ℝ (S ×ˢ (univ : Set V)) := UniqueDiffOn.prod hS uniqueDiffOn_univ
    have hdiff : DifferentiableOn ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) :=
      hF.differentiableOn (by simp)
    -- the state derivative as a jointly `C^{n'}` map
    set F' : ℝ → V → (V →L[ℝ] W) := fun u ξ =>
      (fderivWithin ℝ (fun p : ℝ × V => F p.1 p.2) (S ×ˢ univ) (u, ξ)).comp
        (ContinuousLinearMap.inr ℝ ℝ V) with hF'
    have hF'c : ContDiffOn ℝ n' (fun p : ℝ × V => F' p.1 p.2) (S ×ˢ univ) := by
      have h1 := hF.fderivWithin hUD (m := n') (by exact_mod_cast le_rfl)
      have h2 : ContDiff ℝ n' (fun L : (ℝ × V →L[ℝ] W) =>
          L.comp (ContinuousLinearMap.inr ℝ ℝ V)) :=
        ((ContinuousLinearMap.compL ℝ V (ℝ × V) W).flip
          (ContinuousLinearMap.inr ℝ ℝ V)).contDiff
      exact h2.comp_contDiffOn h1
    have ih' := ih (by omega : j ≤ n') hF'c
    have hcurry : ∀ p ∈ S ×ˢ (univ : Set V),
        iteratedFDeriv ℝ (j + 1) (F p.1) p.2 =
          (continuousMultilinearCurryRightEquiv' ℝ j V W).symm
            (iteratedFDeriv ℝ j (F' p.1) p.2) := by
      intro p hp
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 2
      funext y
      exact bd_fderiv_slice hdiff hp.1 y
    exact ((continuousMultilinearCurryRightEquiv' ℝ j V W).symm.continuous.comp_continuousOn
      ih').congr hcurry

end Slice



section ChainRule

variable {V Y W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- First chain rule, as functions. -/
theorem bd_fderiv_comp_fun {E : Y → W} {Z : V → Y} (hE : ContDiff ℝ 1 E) (hZ : ContDiff ℝ 1 Z) :
    fderiv ℝ (fun x => E (Z x)) = fun y => (fderiv ℝ E (Z y)).comp (fderiv ℝ Z y) := by
  funext y
  exact fderiv_comp y (hE.differentiable (by simp) (Z y)) (hZ.differentiable (by simp) y)

/-- Second derivative of a composite (exact identity). -/
theorem bd_chain2 {E : Y → W} {Z : V → Y} (hE : ContDiff ℝ 2 E) (hZ : ContDiff ℝ 2 Z)
    (ξ h1 h2 : V) :
    fderiv ℝ (fderiv ℝ (fun x => E (Z x))) ξ h1 h2 =
      fderiv ℝ (fderiv ℝ E) (Z ξ) (fderiv ℝ Z ξ h1) (fderiv ℝ Z ξ h2) +
        fderiv ℝ E (Z ξ) (fderiv ℝ (fderiv ℝ Z) ξ h1 h2) := by
  have hE1 : ContDiff ℝ 1 E := hE.of_le (by norm_num)
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by norm_num)
  have hfE : ContDiff ℝ 1 (fderiv ℝ E) := hE.fderiv_right (by norm_num)
  have hfZ : ContDiff ℝ 1 (fderiv ℝ Z) := hZ.fderiv_right (by norm_num)
  have hc : HasFDerivAt (fun y => fderiv ℝ E (Z y))
      ((fderiv ℝ (fderiv ℝ E) (Z ξ)).comp (fderiv ℝ Z ξ)) ξ :=
    ((hfE.differentiable (by simp) (Z ξ)).hasFDerivAt).comp ξ
      (hZ1.differentiable (by simp) ξ).hasFDerivAt
  have hd : HasFDerivAt (fun y => fderiv ℝ Z y) (fderiv ℝ (fderiv ℝ Z) ξ) ξ :=
    (hfZ.differentiable (by simp) ξ).hasFDerivAt
  rw [bd_fderiv_comp_fun hE1 hZ1, (hc.clm_comp hd).fderiv]
  simp [add_comm]

/-- The `k`-th iterated derivative evaluated on a list of vectors is the nested Fréchet derivative (k = 2). -/
theorem bd_iter2 (f : V → W) (ξ h1 h2 : V) :
    iteratedFDeriv ℝ 2 f ξ ![h1, h2] = fderiv ℝ (fderiv ℝ f) ξ h1 h2 := by
  rw [iteratedFDeriv_two_apply]
  simp

/-- The third iterated derivative evaluated on three vectors is the nested Fréchet derivative. -/
theorem bd_iter3 (f : V → W) (ξ h0 h1 h2 : V) :
    iteratedFDeriv ℝ 3 f ξ ![h0, h1, h2] = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) ξ h0 h1 h2 := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  simp [Fin.init]

/-- Evaluating a curried map at two fixed vectors commutes with the derivative. -/
theorem bd_hasFDerivAt_apply2 {Φ : V → (V →L[ℝ] V →L[ℝ] W)} {Φ' : V →L[ℝ] (V →L[ℝ] V →L[ℝ] W)}
    {ξ : V} (h : HasFDerivAt Φ Φ' ξ) (h1 h2 : V) :
    ∃ D : V →L[ℝ] W, HasFDerivAt (fun y => Φ y h1 h2) D ξ ∧ ∀ h0, D h0 = Φ' h0 h1 h2 := by
  have h' := (h.clm_apply (hasFDerivAt_const h1 ξ)).clm_apply (hasFDerivAt_const h2 ξ)
  refine ⟨_, h', fun h0 => ?_⟩
  simp

theorem bd_fderiv_apply2 {Φ : V → (V →L[ℝ] V →L[ℝ] W)} {ξ : V} (h : DifferentiableAt ℝ Φ ξ)
    (h0 h1 h2 : V) :
    fderiv ℝ (fun y => Φ y h1 h2) ξ h0 = fderiv ℝ Φ ξ h0 h1 h2 := by
  obtain ⟨D, hD, hD'⟩ := bd_hasFDerivAt_apply2 h.hasFDerivAt h1 h2
  rw [hD.fderiv, hD']

/-- Third derivative of a composite (exact identity; nested derivatives, outermost direction first). -/
theorem bd_chain3 {E : Y → W} {Z : V → Y} (hE : ContDiff ℝ 3 E) (hZ : ContDiff ℝ 3 Z)
    (ξ h0 h1 h2 : V) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x => E (Z x)))) ξ h0 h1 h2 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (Z ξ) (fderiv ℝ Z ξ h0) (fderiv ℝ Z ξ h1) (fderiv ℝ Z ξ h2) +
      fderiv ℝ (fderiv ℝ E) (Z ξ) (fderiv ℝ (fderiv ℝ Z) ξ h0 h1) (fderiv ℝ Z ξ h2) +
      fderiv ℝ (fderiv ℝ E) (Z ξ) (fderiv ℝ Z ξ h1) (fderiv ℝ (fderiv ℝ Z) ξ h0 h2) +
      fderiv ℝ (fderiv ℝ E) (Z ξ) (fderiv ℝ Z ξ h0) (fderiv ℝ (fderiv ℝ Z) ξ h1 h2) +
      fderiv ℝ E (Z ξ) (fderiv ℝ (fderiv ℝ (fderiv ℝ Z)) ξ h0 h1 h2) := by
  have hE2 : ContDiff ℝ 2 E := hE.of_le (by norm_num)
  have hZ2 : ContDiff ℝ 2 Z := hZ.of_le (by norm_num)
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 (fun x => E (Z x)) := hE.comp hZ
  -- differentiability of the nested derivatives
  have hfE : ContDiff ℝ 2 (fderiv ℝ E) := hE.fderiv_right (by norm_num)
  have hffE : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ E)) := hfE.fderiv_right (by norm_num)
  have hfZ : ContDiff ℝ 2 (fderiv ℝ Z) := hZ.fderiv_right (by norm_num)
  have hffZ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Z)) := hfZ.fderiv_right (by norm_num)
  have hfEd : DifferentiableAt ℝ (fderiv ℝ E) (Z ξ) := hfE.differentiable (by simp) _
  have hffEd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ E)) (Z ξ) := hffE.differentiable (by simp) _
  have hZd : DifferentiableAt ℝ Z ξ := hZ1.differentiable (by simp) _
  have hfZd : DifferentiableAt ℝ (fderiv ℝ Z) ξ := hfZ.differentiable (by simp) _
  have hffZd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Z)) ξ := hffZ.differentiable (by simp) _
  have hΦ : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun x => E (Z x)))) ξ := by
    have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun x => E (Z x)))) :=
      (hf3.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
    exact h2.differentiable (by simp) _
  rw [← bd_fderiv_apply2 hΦ h0 h1 h2]
  have hfun : (fun y => fderiv ℝ (fderiv ℝ (fun x => E (Z x))) y h1 h2) = fun y =>
      (fderiv ℝ (fderiv ℝ E) (Z y) (fderiv ℝ Z y h1) (fderiv ℝ Z y h2) +
        fderiv ℝ E (Z y) (fderiv ℝ (fderiv ℝ Z) y h1 h2)) :=
    funext fun y => bd_chain2 hE2 hZ2 y h1 h2
  rw [hfun]
  -- the pieces
  have hA1 : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ E) (Z y))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (Z ξ)).comp (fderiv ℝ Z ξ)) ξ :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := fderiv ℝ (fderiv ℝ E)) (f := Z) ξ hffEd.hasFDerivAt
      hZd.hasFDerivAt
  have hB1 : HasFDerivAt (fun y => fderiv ℝ E (Z y))
      ((fderiv ℝ (fderiv ℝ E) (Z ξ)).comp (fderiv ℝ Z ξ)) ξ :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := fderiv ℝ E) (f := Z) ξ hfEd.hasFDerivAt hZd.hasFDerivAt
  have hz1 : ∀ h : V, HasFDerivAt (fun y => fderiv ℝ Z y h)
      ((fderiv ℝ Z ξ).comp 0 + (fderiv ℝ (fderiv ℝ Z) ξ).flip h) ξ := fun h =>
    hfZd.hasFDerivAt.clm_apply (hasFDerivAt_const h ξ)
  obtain ⟨D2, hD2, hD2'⟩ := bd_hasFDerivAt_apply2 hffZd.hasFDerivAt h1 h2
  have hA := ((hA1.clm_apply (hz1 h1)).clm_apply (hz1 h2))
  have hB := hB1.clm_apply hD2
  rw [(hA.fun_add hB).fderiv]
  simp [hD2']
  abel

end ChainRule


section Main

open KineticRiesz.Impl.LaneN.Packet (greenKernel dirichlet_green)

/-- The state derivatives of order `≥ 2` of an affine map vanish. -/
theorem bd_affine_iter {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (α : ℝ) (w : V)
    (n : ℕ) (ξ : V) :
    iteratedFDeriv ℝ (n + 2) (fun x : V => α • x + w) ξ = 0 := by
  have hfd : (fun y : V => fderiv ℝ (fun x : V => α • x + w) y) =
      fun _ => α • ContinuousLinearMap.id ℝ V := by
    funext y
    exact (((hasFDerivAt_id y).const_smul α).add_const w).fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, iteratedFDeriv_succ_const]
  simp

/-- Joint continuity of the state derivative from joint continuity of the first iterated derivative. -/
theorem bd_continuousOn_fderiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set (ℝ × V)} {G : ℝ → V → W}
    (hc : ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ 1 (G p.1) p.2) T) :
    ContinuousOn (fun p : ℝ × V => fderiv ℝ (G p.1) p.2) T := by
  have he : ∀ (f : V → W) (y : V), iteratedFDeriv ℝ 0 (fun y => fderiv ℝ f y) y =
      (continuousMultilinearCurryRightEquiv' ℝ 0 V W) (iteratedFDeriv ℝ (0 + 1) f y) := by
    intro f y
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp
  have h0 : ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ 0 (fun y => fderiv ℝ (G p.1) y) p.2) T := by
    simp_rw [he]
    exact (continuousMultilinearCurryRightEquiv' ℝ 0 V W).continuous.comp_continuousOn hc
  exact ((continuousMultilinearCurryFin0 ℝ V (V →L[ℝ] W)).continuous.comp_continuousOn h0).congr
    fun p _ => by simp [iteratedFDeriv_zero_eq_comp]


/-- Pulling the coupling constant out of the Green-weighted integral. -/
theorem bd_integral_coupling {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {τ : ℝ}
    (lam : ℝ) (gk a : ℝ → ℝ) (X : ℝ → V) :
    ∫ v in (0 : ℝ)..τ, (gk v * (lam * a v)) • X v = lam • ∫ v in (0 : ℝ)..τ, (gk v * a v) • X v := by
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [smul_smul]
  congr 1
  ring


/-- The Dirichlet representation of S-C1, applied to every starting point of the family. -/
theorem bd_rep {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {y : Pos d} {lam : ℝ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 τ)) {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 2 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hHc : ContinuousOn (fun p : ℝ × Pos d => E p.1 (Z p.1 p.2)) (Icc 0 τ ×ˢ univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u = (lam * a u) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y) :
    ∀ u ∈ Icc (0 : ℝ) τ, ∀ x : Pos d, Z u x = ((1 - u / τ) • x + (u / τ) • y) -
      ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) • E v (Z v x) := by
  intro u hu x
  have hZx : ContDiffOn ℝ 2 (fun w => Z w x) (Icc 0 τ) := by
    have := hZ.comp (f := fun w : ℝ => (w, x)) (contDiffOn_id.prodMk contDiffOn_const)
      (fun w hw => ⟨hw, mem_univ _⟩)
    exact this
  have hEx : ContinuousOn (fun v => E v (Z v x)) (Icc 0 τ) :=
    hHc.comp (f := fun v : ℝ => (v, x))
      (continuousOn_id.prodMk continuousOn_const) (fun w hw => ⟨hw, mem_univ _⟩)
  have hg : ContinuousOn (fun v => (lam * a v) • E v (Z v x)) (Icc 0 τ) :=
    (continuousOn_const.mul ha).smul hEx
  have := dirichlet_green hτ (Z := fun w => Z w x) (g := fun v => (lam * a v) • E v (Z v x))
    (x0 := x) (x1 := y) hZx hg (hode x) (h0 x) (hτy x) u hu
  simpa only [smul_smul] using this


/-- Differentiation of the Green-weighted integral in the state: the abstract form of S-C2.
`U x = (α • x + w) - ∫_0^τ c(v) H(v, x) dv` with `H` jointly `C^3` on `[0,τ] × V`. -/
theorem bd_iter_formula {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [CompleteSpace V] {τ : ℝ} (hτ : 0 < τ) {H : ℝ → V → V} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 τ))
    (hH : ContDiffOn ℝ 3 (fun p : ℝ × V => H p.1 p.2) (Icc 0 τ ×ˢ univ))
    {U : V → V} (hUs : ContDiff ℝ 3 U) {α : ℝ} {w : V}
    (hU : ∀ x, U x = (α • x + w) - ∫ v in (0 : ℝ)..τ, c v • H v x) (ξ : V) :
    (fderiv ℝ U ξ = α • ContinuousLinearMap.id ℝ V -
        ∫ v in (0 : ℝ)..τ, c v • fderiv ℝ (H v) ξ) ∧
    (∀ n : ℕ, n + 2 ≤ 3 → ∀ m : Fin (n + 2) → V, iteratedFDeriv ℝ (n + 2) U ξ m =
        -∫ v in (0 : ℝ)..τ, c v • iteratedFDeriv ℝ (n + 2) (H v) ξ m) := by
  have huI : uIcc (0 : ℝ) τ = Icc 0 τ := uIcc_of_le hτ.le
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) τ) := uniqueDiffOn_Icc hτ
  have hHs : ∀ v ∈ Icc (0 : ℝ) τ, ContDiff ℝ 3 (H v) := fun v hv => bd_slice_contDiff hH hv
  have hHcont : ∀ j : ℕ, j ≤ 3 → ContinuousOn
      (fun p : ℝ × V => iteratedFDeriv ℝ j (H p.1) p.2) (Icc 0 τ ×ˢ univ) :=
    fun j hj => bd_slice_iteratedFDeriv_continuousOn hS j hj hH
  have hGit : ∀ j : ℕ, j ≤ 3 → ∀ v ∈ Icc (0 : ℝ) τ, ∀ x : V,
      iteratedFDeriv ℝ j (fun x => c v • H v x) x = c v • iteratedFDeriv ℝ j (H v) x := by
    intro j hj v hv x
    exact iteratedFDeriv_const_smul_apply'
      (((hHs v hv).of_le (by exact_mod_cast hj)).contDiffAt)
  have hGs : ∀ n : ℕ, n ≤ 3 → ∀ v ∈ uIcc (0 : ℝ) τ, ContDiff ℝ (n : ℕ) (fun x => c v • H v x) := by
    intro n hn v hv
    rw [huI] at hv
    exact ((hHs v hv).of_le (by exact_mod_cast hn)).const_smul (c v)
  have hGcont : ∀ j : ℕ, j ≤ 3 → ContinuousOn
      (fun p : ℝ × V => iteratedFDeriv ℝ j (fun x => c p.1 • H p.1 x) p.2)
      (uIcc (0 : ℝ) τ ×ˢ univ) := by
    intro j hj
    rw [huI]
    exact ((hc.comp continuousOn_fst (fun p hp => hp.1)).smul (hHcont j hj)).congr
      (fun p hp => hGit j hj p.1 hp.1 p.2)
  have hI : ∀ k : ℕ, k ≤ 3 → iteratedFDeriv ℝ k (fun x => ∫ v in (0 : ℝ)..τ, c v • H v x) ξ =
      ∫ v in (0 : ℝ)..τ, c v • iteratedFDeriv ℝ k (H v) ξ := by
    intro k hk
    rw [bd_iteratedFDeriv_integral_param (a := 0) (b := τ) k (G := fun v x => c v • H v x)
      (hGs k hk) (fun j hj => hGcont j (by omega)) ξ]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [huI] at hv
    exact hGit k hk v hv ξ
  -- the integral part is smooth, because it is the affine part minus `U`
  have hfun : U = fun x => (α • x + w) - ∫ v in (0 : ℝ)..τ, c v • H v x := funext hU
  have hIs : ContDiff ℝ 3 (fun x => ∫ v in (0 : ℝ)..τ, c v • H v x) := by
    have h : (fun x => ∫ v in (0 : ℝ)..τ, c v • H v x) = fun x => (α • x + w) - U x := by
      funext x
      rw [hU x]
      abel
    rw [h]
    exact ((contDiff_id.const_smul α).add contDiff_const).sub hUs
  have haff : ContDiff ℝ 3 (fun x : V => α • x + w) := (contDiff_id.const_smul α).add contDiff_const
  constructor
  · -- first derivative
    have hc0 : ContinuousOn (fun p : ℝ × V => c p.1 • H p.1 p.2) (uIcc (0 : ℝ) τ ×ˢ univ) := by
      rw [huI]
      exact (hc.comp continuousOn_fst (fun p hp => hp.1)).smul hH.continuousOn
    have hc1 := bd_continuousOn_fderiv (G := fun v x => c v • H v x)
      (T := uIcc (0 : ℝ) τ ×ˢ univ) (hGcont 1 (by norm_num))
    have hd : ∀ v ∈ uIcc (0 : ℝ) τ, Differentiable ℝ (fun x => c v • H v x) := fun v hv =>
      (hGs 1 (by norm_num) v hv).differentiable (by simp)
    have hderiv := bd_hasFDerivAt_integral_param (G := fun v x => c v • H v x) hd hc0 hc1 ξ
    have hfd : ∀ v ∈ uIcc (0 : ℝ) τ, fderiv ℝ (fun x => c v • H v x) ξ = c v • fderiv ℝ (H v) ξ := by
      intro v hv
      rw [huI] at hv
      exact fderiv_const_smul (((hHs v hv).differentiable (by simp)) ξ) (c v)
    have hint : (∫ v in (0 : ℝ)..τ, fderiv ℝ (fun x => c v • H v x) ξ) =
        ∫ v in (0 : ℝ)..τ, c v • fderiv ℝ (H v) ξ :=
      intervalIntegral.integral_congr hfd
    rw [hint] at hderiv
    have haffd : HasFDerivAt (fun x : V => α • x + w) (α • ContinuousLinearMap.id ℝ V) ξ :=
      ((hasFDerivAt_id ξ).const_smul α).add_const w
    rw [hfun]
    exact (haffd.sub hderiv).fderiv
  · intro n hn m
    have hk : n + 2 ≤ 3 := hn
    have hsub : (fun x : V => (α • x + w) - ∫ v in (0 : ℝ)..τ, c v • H v x) =
        (fun x : V => α • x + w) - (fun x => ∫ v in (0 : ℝ)..τ, c v • H v x) := rfl
    rw [hfun, hsub, iteratedFDeriv_sub_apply
      ((haff.of_le (by exact_mod_cast hk)).contDiffAt)
      ((hIs.of_le (by exact_mod_cast hk)).contDiffAt), bd_affine_iter,
      hI (n + 2) hk, zero_sub]
    have hint : IntervalIntegrable (fun v => c v • iteratedFDeriv ℝ (n + 2) (H v) ξ) volume 0 τ := by
      apply ContinuousOn.intervalIntegrable
      rw [huI]
      exact hc.smul ((hHcont (n + 2) hk).comp (f := fun v : ℝ => (v, ξ))
        (continuousOn_id.prodMk continuousOn_const) (fun v hv => ⟨hv, mem_univ _⟩))
    have hev := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 2) => V) V m) hint
    simp only [ContinuousMultilinearMap.apply_apply, _root_.smul_apply] at hev
    simp only [_root_.neg_apply, hev]


/-- **S-C2 (`boundary_deriv_identities`).**  Differentiating the Dirichlet representation of S-C1
(`dirichlet_green`) in the state `ξ`, for `k = 1, 2, 3`, under the integral:
`D_ξ Z_u - (1-u/τ) I = -λ ∫ G_τ(u,v) a(v) DE_v(Z_v) D_ξ Z_v dv`, and the `D²`, `D³` analogues with the
explicit remainder terms of the source (l.7387-7426).  `Z, E` are jointly `C³` on `[0,τ] × E`,
`Z'' = λ a E(Z)`, `Z_0 = ξ`, `Z_τ = y`. -/
theorem boundary_deriv_identities {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {y : Pos d} {lam : ℝ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 τ)) {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u = (lam * a u) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y) :
    ∀ u ∈ Icc (0 : ℝ) τ, ∀ ξ : Pos d,
      (fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d) =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * a v) •
          (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)) ∧
      (∀ h1 h2 : Pos d, iteratedFDeriv ℝ 2 (Z u) ξ ![h1, h2] =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * a v) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2])) ∧
      (∀ h1 h2 h3 : Pos d, iteratedFDeriv ℝ 3 (Z u) ξ ![h1, h2, h3] =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * a v) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
            iteratedFDeriv ℝ 3 (E v) (Z v ξ)
              ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3])) := by
  intro u hu ξ
  have hHc : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 (Z p.1 p.2)) (Icc 0 τ ×ˢ univ) :=
    hE.comp (contDiffOn_fst.prodMk hZ) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hZs : ∀ v ∈ Icc (0 : ℝ) τ, ContDiff ℝ 3 (Z v) := fun v hv => bd_slice_contDiff hZ hv
  have hEs : ∀ v ∈ Icc (0 : ℝ) τ, ContDiff ℝ 3 (E v) := fun v hv => bd_slice_contDiff hE hv
  have hrep := bd_rep hτ ha (hZ.of_le (by norm_num)) hHc.continuousOn hode h0 hτy u hu
  have hgk : Continuous (fun v => greenKernel τ u v) := by
    have h : (fun v => greenKernel τ u v) = fun v => min u v * (τ - max u v) / τ := rfl
    rw [h]
    fun_prop
  have hc : ContinuousOn (fun v => greenKernel τ u v * (lam * a v)) (Icc 0 τ) :=
    hgk.continuousOn.mul (continuousOn_const.mul ha)
  obtain ⟨hd1, hd23⟩ := bd_iter_formula hτ hc hHc (hZs u hu) (α := 1 - u / τ) (w := (u / τ) • y)
    (fun x => hrep x) ξ
  refine ⟨?_, ?_, ?_⟩
  · -- first derivative
    have hpt : ∀ v ∈ Icc (0 : ℝ) τ, fderiv ℝ (fun x => E v (Z v x)) ξ =
        (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ) := fun v hv => by
      rw [bd_fderiv_comp_fun ((hEs v hv).of_le (by norm_num)) ((hZs v hv).of_le (by norm_num))]
    have hint : (∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
        fderiv ℝ (fun x => E v (Z v x)) ξ) = ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
          (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hτ.le] at hv
      rw [hpt v hv]
    rw [hd1, hint, bd_integral_coupling lam (fun v => greenKernel τ u v) a, sub_sub_cancel_left]
    exact (neg_smul lam _).symm
  · intro h1 h2
    have hpt : ∀ v ∈ Icc (0 : ℝ) τ, iteratedFDeriv ℝ 2 (fun x => E v (Z v x)) ξ ![h1, h2] =
        fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
          iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2] := by
      intro v hv
      simp only [bd_iter2]
      rw [bd_chain2 ((hEs v hv).of_le (by norm_num)) ((hZs v hv).of_le (by norm_num)) ξ h1 h2]
      abel
    have hint : (∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
        iteratedFDeriv ℝ 2 (fun x => E v (Z v x)) ξ ![h1, h2]) =
        ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2]) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hτ.le] at hv
      rw [hpt v hv]
    rw [hd23 0 (by norm_num) ![h1, h2], hint, bd_integral_coupling lam (fun v => greenKernel τ u v) a,
      neg_smul]
  · intro h1 h2 h3
    have hpt : ∀ v ∈ Icc (0 : ℝ) τ, iteratedFDeriv ℝ 3 (fun x => E v (Z v x)) ξ ![h1, h2, h3] =
        fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
            iteratedFDeriv ℝ 3 (E v) (Z v ξ)
              ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3] := by
      intro v hv
      have hsymm : ∀ p q : Pos d, fderiv ℝ (fderiv ℝ (E v)) (Z v ξ) p q =
          fderiv ℝ (fderiv ℝ (E v)) (Z v ξ) q p := fun p q =>
        ((hEs v hv).contDiffAt (x := Z v ξ)).isSymmSndFDerivAt (by norm_num) p q
      simp only [bd_iter2, bd_iter3]
      rw [bd_chain3 (hEs v hv) (hZs v hv) ξ h1 h2 h3,
        hsymm (fderiv ℝ (Z v) ξ h2) (fderiv ℝ (fderiv ℝ (Z v)) ξ h1 h3),
        hsymm (fderiv ℝ (Z v) ξ h1) (fderiv ℝ (fderiv ℝ (Z v)) ξ h2 h3)]
      abel
    have hint : (∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
        iteratedFDeriv ℝ 3 (fun x => E v (Z v x)) ξ ![h1, h2, h3]) =
        ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (lam * a v)) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
            iteratedFDeriv ℝ 3 (E v) (Z v ξ)
              ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3]) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hτ.le] at hv
      rw [hpt v hv]
    rw [hd23 1 (by norm_num) ![h1, h2, h3], hint,
      bd_integral_coupling lam (fun v => greenKernel τ u v) a, neg_smul]


/-- **S-C2 with the exact source weight** `a(v) = (1-v)^(s-2)` (source l.7387-7426, `0 < τ < 1`, conformal
system `Y'' = λ a(u) E_u(Y)`): the instance of `boundary_deriv_identities`. -/
theorem boundary_deriv_identities_conformal {d : ℕ} {τ s lam : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    {y : Pos d} {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
        (lam * (1 - u) ^ (s - 2)) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y) :
    ∀ u ∈ Icc (0 : ℝ) τ, ∀ ξ : Pos d,
      (fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d) =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
          (fderiv ℝ (E v) (Z v ξ)).comp (fderiv ℝ (Z v) ξ)) ∧
      (∀ h1 h2 : Pos d, iteratedFDeriv ℝ 2 (Z u) ξ ![h1, h2] =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2])) ∧
      (∀ h1 h2 h3 : Pos d, iteratedFDeriv ℝ 3 (Z u) ξ ![h1, h2, h3] =
        -lam • ∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) •
          (fderiv ℝ (E v) (Z v ξ) (iteratedFDeriv ℝ 3 (Z v) ξ ![h1, h2, h3]) +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h2], fderiv ℝ (Z v) ξ h3] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h1, h3], fderiv ℝ (Z v) ξ h2] +
            iteratedFDeriv ℝ 2 (E v) (Z v ξ) ![iteratedFDeriv ℝ 2 (Z v) ξ ![h2, h3], fderiv ℝ (Z v) ξ h1] +
            iteratedFDeriv ℝ 3 (E v) (Z v ξ)
              ![fderiv ℝ (Z v) ξ h1, fderiv ℝ (Z v) ξ h2, fderiv ℝ (Z v) ξ h3])) := by
  have ha : ContinuousOn (fun v : ℝ => (1 - v) ^ (s - 2)) (Icc 0 τ) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      (fun v hv => Or.inl (by linarith [hv.2, hτ1]))
  exact boundary_deriv_identities hτ (a := fun v => (1 - v) ^ (s - 2)) ha hZ hE hode h0 hτy

end Main

end KineticRiesz.Impl.LaneM.Packet
