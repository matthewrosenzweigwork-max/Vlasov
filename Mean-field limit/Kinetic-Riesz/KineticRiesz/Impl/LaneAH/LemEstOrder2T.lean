module

public import KineticRiesz.Frozen.LaneF.CompField
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2
public import KineticRiesz.Impl.Holtsmark.FlowJointC1
public import KineticRiesz.Impl.Holtsmark.FlowJointC2
public import KineticRiesz.Impl.LaneA.LemEstFieldC2

/-!
# lem:est LE-8e-t (lane AH, helper for lane A): joint `(t,x)`-continuity of `D^j 𝒯F`, `j ≤ 2`

Proves `le8e_t` (statement byte-copied from Workers/AH/shared/LE8e_t.lean.txt, sha256 a9611c77, confirmed by lane A)
as `le8e_t_holds`.
* species level: `g_t = f₀ ∘ Y_{t,0}` is `C²`; `(t,y) ↦ g_t y, D g_t y, D² g_t y` are jointly continuous
  (`flow_density_cont`: staged `FlowJointC1/C2` + the chain rule, `second_deriv_clm`);
* convolution level: `D^k (K̃ ⋆ g_t) = K̃ ⋆_{L_k} D^k g_t` and `continuousOn_convolution_right_with_param`
  (`family_iter_cont`);
* assembly: `compField` is `∑ ω_i (K̃ ⋆ g_{i,t})(·, 0)` (`LemEstFieldC2.densField_eq_conv`, uses `0 ≤ f₀`), and
  `iteratedFDeriv` commutes with the sum, the scalar and `x ↦ (x,0)` (`sum_comp_iter_cont`).
Self-contained: imports only staged modules (no dependency on `LemEstOrder2`).
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneAH.LemEstOrder2T

/-- Second derivative of a composition. -/
theorem comp_second_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {A : X → X} (hf : ContDiff ℝ 2 f) (hA : ContDiff ℝ 2 A) (x u v : X) :
    fderiv ℝ (fderiv ℝ (f ∘ A)) x u v =
      fderiv ℝ (fderiv ℝ f) (A x) (fderiv ℝ A x u) (fderiv ℝ A x v) +
        fderiv ℝ f (A x) (fderiv ℝ (fderiv ℝ A) x u v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hA1 : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hDA : ContDiff ℝ 1 (fderiv ℝ A) := hA.fderiv_right (m := 1) (by norm_num)
  have hDf' : Differentiable ℝ (fderiv ℝ f) := hDf.differentiable (by norm_num)
  have hDA' : Differentiable ℝ (fderiv ℝ A) := hDA.differentiable (by norm_num)
  have hfd : fderiv ℝ (f ∘ A) = fun y => (fderiv ℝ f (A y)).comp (fderiv ℝ A y) := by
    funext y; exact fderiv_comp y (hf1 (A y)) (hA1 y)
  have hc : HasFDerivAt (fun y => fderiv ℝ f (A y))
      ((fderiv ℝ (fderiv ℝ f) (A x)).comp (fderiv ℝ A x)) x :=
    (hDf' (A x)).hasFDerivAt.comp x (hA1 x).hasFDerivAt
  have hd : HasFDerivAt (fun y => fderiv ℝ A y) (fderiv ℝ (fderiv ℝ A) x) x :=
    (hDA' x).hasFDerivAt
  have h := hc.clm_comp hd
  rw [hfd, h.fderiv]
  simp
  exact add_comm _ _

theorem iter_one_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (p : E) :
    iteratedFDeriv ℝ 1 g p = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ g p) :=
  ContinuousMultilinearMap.ext fun m => by simp

/-- Iterated derivatives of order `≤ 2` are jointly continuous as soon as the first two plain
Fréchet derivatives and the function are. -/
theorem iter_cont_of_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ} {f : ℝ → E → F}
    (h0 : ContinuousOn (fun q : ℝ × E => f q.1 q.2) (S ×ˢ univ))
    (h1 : ContinuousOn (fun q : ℝ × E => fderiv ℝ (f q.1) q.2) (S ×ˢ univ))
    (h2 : ContinuousOn (fun q : ℝ × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2) (S ×ˢ univ)) :
    ∀ j ≤ 2, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (f q.1) q.2) (S ×ˢ univ) := by
  intro j hj
  interval_cases j
  · exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn h0
  · have : (fun q : ℝ × E => iteratedFDeriv ℝ 1 (f q.1) q.2) =
        fun q => (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (f q.1) q.2) :=
      funext fun q => iter_one_eq _ _
    rw [this]
    exact (continuousMultilinearCurryFin1 ℝ E F).symm.continuous.comp_continuousOn h1
  · have : (fun q : ℝ × E => iteratedFDeriv ℝ 2 (f q.1) q.2) =
        fun q => (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
          ((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm (fderiv ℝ (fderiv ℝ (f q.1)) q.2)) :=
      funext fun q => by
        have := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := 1) (f := f q.1) (x := q.2)
        refine this.trans ?_
        exact congrArg _ (iter_one_eq (fderiv ℝ (f q.1)) q.2)
    rw [this]
    exact (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm.continuous.comp_continuousOn
      ((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.continuous.comp_continuousOn h2)

/-- The finite weighted sum of `K i t ∘ ι` has jointly continuous iterated derivatives of order
`≤ 2`, given those of the summands. -/
theorem sum_comp_iter_cont {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ω : Fin n → ℝ) (ι : G →L[ℝ] E) {S : Set ℝ} {K : Fin n → ℝ → E → F}
    (hK : ∀ i, ∀ t ∈ S, ContDiff ℝ 2 (K i t))
    (hKc : ∀ i, ∀ j ≤ 2,
      ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (K i q.1) q.2) (S ×ˢ univ)) :
    (∀ t ∈ S, ContDiff ℝ 2 (fun x => ∑ i, ω i • K i t (ι x))) ∧
    ∀ j ≤ 2, ContinuousOn
      (fun q : ℝ × G => iteratedFDeriv ℝ j (fun x => ∑ i, ω i • K i q.1 (ι x)) q.2) (S ×ˢ univ) := by
  have hcd : ∀ t ∈ S, ∀ i, ContDiff ℝ 2 (fun x => ω i • K i t (ι x)) := fun t ht i =>
    ((hK i t ht).comp ι.contDiff).const_smul (ω i)
  refine ⟨fun t ht => ContDiff.sum fun i _ => hcd t ht i, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  refine ContinuousOn.congr (f := fun q : ℝ × G => ∑ i, ω i •
    (iteratedFDeriv ℝ j (K i q.1) (ι q.2)).compContinuousLinearMap (fun _ => ι)) ?_ ?_
  · have hmaps : MapsTo (fun q : ℝ × G => (q.1, ι q.2)) (S ×ˢ (univ : Set G))
        (S ×ˢ (univ : Set E)) := fun q hq => ⟨hq.1, mem_univ _⟩
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hcont := (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin j => ι)).continuous.comp_continuousOn
      ((hKc i j hj).comp (by fun_prop : Continuous fun q : ℝ × G => (q.1, ι q.2)).continuousOn
        hmaps)
    exact hcont.const_smul (ω i)
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hcd t ht i).of_le hj').contDiffAt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ContDiffAt ℝ j (fun z => K i t (ι z)) x :=
      (((hK i t ht).comp ι.contDiff).of_le hj').contDiffAt
    refine (iteratedFDeriv_const_smul_apply' (a := ω i) hc).trans ?_
    congr 1
    exact ι.iteratedFDeriv_comp_right (hK i t ht) x hj'

/-- Second derivative of `f ∘ A` as an operator identity. -/
theorem second_deriv_clm {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ}
    {A : B → B} (hf : ContDiff ℝ 2 f) (hA : ContDiff ℝ 2 A) (x : B) :
    fderiv ℝ (fderiv ℝ (f ∘ A)) x =
      ((ContinuousLinearMap.compL ℝ B B ℝ).flip (fderiv ℝ A x)).comp
          ((fderiv ℝ (fderiv ℝ f) (A x)).comp (fderiv ℝ A x)) +
        (ContinuousLinearMap.compL ℝ B B ℝ (fderiv ℝ f (A x))).comp (fderiv ℝ (fderiv ℝ A) x) := by
  ext u v
  rw [comp_second_deriv hf hA x u v]
  simp

/-- First derivative of `f ∘ A` as an operator identity. -/
theorem first_deriv_clm {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ}
    {A : B → B} (hf : ContDiff ℝ 2 f) (hA : ContDiff ℝ 2 A) (x : B) :
    fderiv ℝ (f ∘ A) x = (fderiv ℝ f (A x)).comp (fderiv ℝ A x) :=
  fderiv_comp x ((hf.differentiable (by norm_num)) (A x)) ((hA.differentiable (by norm_num)) x)

section Main

open MeasureTheory Filter Topology Metric
open scoped Convolution
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.Holtsmark KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEstFieldC2

variable {d : ℕ}

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

noncomputable local instance instT₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instT₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instT₃ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instT₄ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instT₅ : NormedAddCommGroup (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instT₆ : NormedSpace ℝ (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instT₇ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instT₈ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- The bilinear pairing used for `D (K̃ ⋆ g)`. -/
noncomputable def L1T (d : ℕ) : Pos d →L[ℝ] (Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Pos d) :=
  ContinuousLinearMap.precompR (Phase d) (smulBil d)

/-- The bilinear pairing used for `D² (K̃ ⋆ g)`. -/
noncomputable def L2T (d : ℕ) :
    Pos d →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  ContinuousLinearMap.precompR (Phase d) (L1T d)

/-- Derivatives of `K̃ ⋆ g` for a compactly supported `C²` density: they move onto `g`. -/
theorem conv_deriv_eqs (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {g : Phase d → ℝ}
    (hg : ContDiff ℝ 2 g) (hcg : HasCompactSupport g) :
    ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] g) ∧
    fderiv ℝ (kTil s ⋆[smulBil d, volume] g) = kTil s ⋆[L1T d, volume] fderiv ℝ g ∧
    fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) =
      kTil s ⋆[L2T d, volume] fderiv ℝ (fderiv ℝ g) := by
  have hK := locallyIntegrable_kTil hd s hsd
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcg1 : HasCompactSupport (fderiv ℝ g) := hcg.fderiv (𝕜 := ℝ)
  have hF1 : ∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g)
      ((kTil s ⋆[L1T d, volume] fderiv ℝ g) p) p := fun p =>
    hcg.hasFDerivAt_convolution_right (smulBil d) hK hg1 p
  have hF2 : ∀ p, HasFDerivAt (kTil s ⋆[L1T d, volume] fderiv ℝ g)
      ((kTil s ⋆[L2T d, volume] fderiv ℝ (fderiv ℝ g)) p) p := fun p =>
    hcg1.hasFDerivAt_convolution_right (L1T d) hK hdg p
  have hfd1 : fderiv ℝ (kTil s ⋆[smulBil d, volume] g) = kTil s ⋆[L1T d, volume] fderiv ℝ g :=
    funext fun p => (hF1 p).fderiv
  refine ⟨?_, hfd1, ?_⟩
  · have := hcg.contDiff_convolution_right (n := 2) (smulBil d) hK (by exact_mod_cast hg)
    exact_mod_cast this
  · rw [hfd1]; funext p; exact (hF2 p).fderiv

/-- The `C²` convolution `K̃ ⋆ g_t` and its first two derivatives are jointly continuous in
`(t, p)` when the density and its first two derivatives are, with uniform compact support. -/
theorem family_iter_cont (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {g : ℝ → Phase d → ℝ} {S : Set ℝ}
    {R : ℝ} (hg : ∀ t ∈ S, ContDiff ℝ 2 (g t)) (hR : ∀ t ∈ S, ∀ y, g t y ≠ 0 → ‖y‖ ≤ R)
    (hc0 : ContinuousOn (fun q : ℝ × Phase d => g q.1 q.2) (S ×ˢ univ))
    (hc1 : ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (g q.1) q.2) (S ×ˢ univ))
    (hc2 : ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (fderiv ℝ (g q.1)) q.2) (S ×ˢ univ)) :
    (∀ t ∈ S, ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] g t)) ∧
    ∀ j ≤ 2, ContinuousOn
      (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (kTil s ⋆[smulBil d, volume] g q.1) q.2)
      (S ×ˢ univ) := by
  have hK := locallyIntegrable_kTil hd s hsd
  have hts : ∀ t ∈ S, tsupport (g t) ⊆ closedBall 0 R := fun t ht =>
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (hR t ht y hy)) isClosed_closedBall
  have hcg : ∀ t ∈ S, HasCompactSupport (g t) := fun t ht =>
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) (hts t ht)
  have hR1 : ∀ t ∈ S, ∀ y, fderiv ℝ (g t) y ≠ 0 → ‖y‖ ≤ R := fun t ht y hy =>
    mem_closedBall_zero_iff.1 (hts t ht (support_fderiv_subset ℝ hy))
  have hR2 : ∀ t ∈ S, ∀ y, fderiv ℝ (fderiv ℝ (g t)) y ≠ 0 → ‖y‖ ≤ R := fun t ht y hy =>
    mem_closedBall_zero_iff.1
      (hts t ht (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ hy)))
  have hder := fun t ht => conv_deriv_eqs hd hsd (hg t ht) (hcg t ht)
  refine ⟨fun t ht => (hder t ht).1, ?_⟩
  have hgs0 : ∀ t y, t ∈ S → y ∉ closedBall (0 : Phase d) R → g t y = 0 := fun t y ht hy => by
    by_contra h
    exact hy (mem_closedBall_zero_iff.2 (hR t ht y h))
  have hgs1 : ∀ t y, t ∈ S → y ∉ closedBall (0 : Phase d) R → fderiv ℝ (g t) y = 0 :=
    fun t y ht hy => by
      by_contra h
      exact hy (mem_closedBall_zero_iff.2 (hR1 t ht y h))
  have hgs2 : ∀ t y, t ∈ S → y ∉ closedBall (0 : Phase d) R → fderiv ℝ (fderiv ℝ (g t)) y = 0 :=
    fun t y ht hy => by
      by_contra h
      exact hy (mem_closedBall_zero_iff.2 (hR2 t ht y h))
  have hcv0 : ContinuousOn (fun q : ℝ × Phase d => (kTil s ⋆[smulBil d, volume] g q.1) q.2)
      (S ×ˢ univ) :=
    continuousOn_convolution_right_with_param (smulBil d) (g := g) (s := S)
      (isCompact_closedBall (0 : Phase d) R) hgs0 hK hc0
  have hcv1 : ContinuousOn (fun q : ℝ × Phase d => (kTil s ⋆[L1T d, volume] fderiv ℝ (g q.1)) q.2)
      (S ×ˢ univ) :=
    continuousOn_convolution_right_with_param (L1T d) (g := fun t => fderiv ℝ (g t)) (s := S)
      (isCompact_closedBall (0 : Phase d) R) hgs1 hK hc1
  have hcv2 : ContinuousOn
      (fun q : ℝ × Phase d => (kTil s ⋆[L2T d, volume] fderiv ℝ (fderiv ℝ (g q.1))) q.2)
      (S ×ˢ univ) :=
    continuousOn_convolution_right_with_param (L2T d) (g := fun t => fderiv ℝ (fderiv ℝ (g t)))
      (s := S) (isCompact_closedBall (0 : Phase d) R) hgs2 hK hc2
  refine iter_cont_of_deriv (f := fun t => kTil s ⋆[smulBil d, volume] g t) hcv0 ?_ ?_
  · refine hcv1.congr ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    exact congrFun (hder t ht).2.1 y
  · refine hcv2.congr ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    exact congrFun (hder t ht).2.2 y

/-- The transported densities `g_t = f₀ ∘ Y_{t,0}` are `C²`, and `g`, `D g`, `D² g` are jointly
continuous in `(t, y) ∈ [0,T] × Phase d`. -/
theorem flow_density_cont {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ 2 f₀) {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → Phase d → Phase d} {D : ℝ → Phase d → Phase d →L[ℝ] Phase d}
    {D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)} {L L2 : ℝ}
    (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2) {Y : ℝ → ℝ → Phase d → Phase d}
    (hY : IsFlowOf H T Y) :
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (fun y => f₀ (Y t 0 y))) ∧
    ContinuousOn (fun q : ℝ × Phase d => f₀ (Y q.1 0 q.2)) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (fun y => f₀ (Y q.1 0 y)) q.2)
      (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (fderiv ℝ (fun y => f₀ (Y q.1 0 y))) q.2)
      (Icc 0 T ×ˢ univ) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hA : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (Y t 0) := fun t ht =>
    (hF.flow_c2_two_sided h2 hT hY ht h0).1
  have hmaps : MapsTo (fun q : ℝ × Phase d => (q.1, (0 : ℝ), q.2)) (Icc 0 T ×ˢ (univ : Set (Phase d)))
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ (univ : Set (Phase d)))) := fun q hq => ⟨hq.1, h0, mem_univ _⟩
  have hAc : ContinuousOn (fun q : ℝ × Phase d => Y q.1 0 q.2) (Icc 0 T ×ˢ univ) :=
    (hF.flow_continuousOn hY).comp
      (by fun_prop : Continuous fun q : ℝ × Phase d => (q.1, (0 : ℝ), q.2)).continuousOn hmaps
  have hJ : ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (Y q.1 0) q.2) (Icc 0 T ×ˢ univ) :=
    hF.jointC1_continuousOn hY h0
  have hJ2 : ContinuousOn (fun q : ℝ × Phase d => fderiv ℝ (fderiv ℝ (Y q.1 0)) q.2)
      (Icc 0 T ×ˢ univ) := hF.jointC2_continuousOn h2 hT hY h0
  have hDf : ContDiff ℝ 1 (fderiv ℝ f₀) := hf₀.fderiv_right (m := 1) (by norm_num)
  have hDfc : Continuous (fderiv ℝ f₀) := hDf.continuous
  have hD2fc : Continuous (fderiv ℝ (fderiv ℝ f₀)) := hDf.continuous_fderiv one_ne_zero
  refine ⟨fun t ht => hf₀.comp (hA t ht), hf₀.continuous.comp_continuousOn hAc, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun q : ℝ × Phase d =>
      (fderiv ℝ f₀ (Y q.1 0 q.2)).comp (fderiv ℝ (Y q.1 0) q.2))
      ((hDfc.comp_continuousOn hAc).clm_comp hJ) ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    exact first_deriv_clm hf₀ (hA t ht) y
  · refine ContinuousOn.congr (f := fun q : ℝ × Phase d =>
      ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) ℝ).flip (fderiv ℝ (Y q.1 0) q.2)).comp
          ((fderiv ℝ (fderiv ℝ f₀) (Y q.1 0 q.2)).comp (fderiv ℝ (Y q.1 0) q.2)) +
        (ContinuousLinearMap.compL ℝ (Phase d) (Phase d) ℝ (fderiv ℝ f₀ (Y q.1 0 q.2))).comp
          (fderiv ℝ (fderiv ℝ (Y q.1 0)) q.2)) ?_ ?_
    · refine ContinuousOn.add ?_ ?_
      · exact ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) ℝ).flip.continuous.comp_continuousOn
          hJ).clm_comp ((hD2fc.comp_continuousOn hAc).clm_comp hJ)
      · exact ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) ℝ).continuous.comp_continuousOn
          (hDfc.comp_continuousOn hAc)).clm_comp hJ2
    · rintro ⟨t, y⟩ ⟨ht, -⟩
      exact second_deriv_clm hf₀ (hA t ht) y

/-- **LE-8e-t.** -/
theorem le8e_t_core (hd : 1 ≤ d) {n : ℕ} {s : ℝ} (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (ω : Fin n → ℝ) {Y : Fin n → ℝ → ℝ → Phase d → Phase d} {T R : ℝ} (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 2 f₀) (hnn : ∀ z, 0 ≤ f₀ z)
    (hfl : ∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L L2 : ℝ),
      IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (Y i))
    (hR : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) :
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (compField s f₀ ω Y t)) ∧
    ∀ j ≤ 2, ContinuousOn
      (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (compField s f₀ ω Y p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  choose H D D2 L L2 hh using hfl
  have hsp : ∀ i, (∀ t ∈ Icc (0 : ℝ) T,
        ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] fun y => f₀ (Y i t 0 y))) ∧
      ∀ j ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j
        (kTil s ⋆[smulBil d, volume] fun y => f₀ (Y i q.1 0 y)) q.2) (Icc 0 T ×ˢ univ) := fun i => by
    obtain ⟨hgd, hc0, hc1, hc2⟩ :=
      flow_density_cont hf₀ hT (hh i).1 (hh i).2.1 (hh i).2.2
    exact family_iter_cont hd hsd (g := fun t y => f₀ (Y i t 0 y)) (S := Icc 0 T) (R := R) hgd
      (hR i) hc0 hc1 hc2
  have hsum := sum_comp_iter_cont ω (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) (S := Icc (0 : ℝ) T)
    (K := fun i t => kTil s ⋆[smulBil d, volume] fun y => f₀ (Y i t 0 y))
    (fun i => (hsp i).1) (fun i => (hsp i).2)
  have heq : ∀ t ∈ Icc (0 : ℝ) T, compField s f₀ ω Y t = fun x => ∑ i, ω i •
      (kTil s ⋆[smulBil d, volume] fun y => f₀ (Y i t 0 y)) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x) := by
    intro t ht
    funext x
    unfold compField
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmeas : Measurable (compDens f₀ Y i t) :=
      (hf₀.continuous.comp ((((hh i).1).flow_c2_two_sided (hh i).2.1 hT (hh i).2.2 ht h0).1.continuous)).measurable
    rw [densField_eq_conv s hmeas (fun y => hnn _) x]
    rfl
  refine ⟨fun t ht => ?_, fun j hj => ?_⟩
  · rw [heq t ht]; exact hsum.1 t ht
  · refine (hsum.2 j hj).congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only
    rw [heq t ht]

end Main

end KineticRiesz.Impl.LaneAH.LemEstOrder2T

open Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.Holtsmark

@[expose]
def le8e_t : Prop :=
  ∀ (d n : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (Y : Fin n → ℝ → ℝ → Phase d → Phase d) (T R : ℝ),
    0 ≤ T → ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) →
    (∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L L2 : ℝ),
      IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (Y i)) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (compField s f₀ ω Y t)) ∧
    ∀ j ≤ 2, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (compField s f₀ ω Y p.1) p.2)
      (Icc 0 T ×ˢ univ)

/-- **LE-8e-t.** Joint `(t,x)`-continuity of `D^j 𝒯F`, `j ≤ 2`, and `C²` regularity at each time. -/
theorem le8e_t_holds : le8e_t := by
  intro d n s hd _ hsd f₀ ω Y T R hT hf₀ hnn hfl hR
  exact KineticRiesz.Impl.LaneAH.LemEstOrder2T.le8e_t_core hd hsd ω hT hf₀ hnn hfl hR

@[expose]
def le8e_t0 : Prop :=
  ∀ (d n : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (Y : Fin n → ℝ → ℝ → Phase d → Phase d) (T R : ℝ),
    0 ≤ T → ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) →
    (∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L L2 : ℝ),
      IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (Y i)) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (compField s f₀ ω Y t)) ∧
    ContinuousOn (fun p : ℝ × Pos d => compField s f₀ ω Y p.1 p.2) (Icc 0 T ×ˢ univ)

/-- **LE-8e-t0.** The weakening of `le8e_t` that keeps `C²` at each time and the joint continuity of
`compField` itself (the `j = 0` part). -/
theorem le8e_t0_holds : le8e_t0 := by
  intro d n s hd _ hsd f₀ ω Y T R hT hf₀ hnn hfl hR
  obtain ⟨h1, h2⟩ := KineticRiesz.Impl.LaneAH.LemEstOrder2T.le8e_t_core hd hsd ω hT hf₀ hnn hfl hR
  refine ⟨h1, ?_⟩
  have e := (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.comp_continuousOn
    (h2 0 (by norm_num))
  refine e.congr ?_
  rintro ⟨t, x⟩ -
  exact ((continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).apply_symm_apply _).symm
