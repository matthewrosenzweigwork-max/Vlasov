module

public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# [FLOW-CD] v2 node V6 (part a): uniform bounds on `D chartQ`, `D² chartQ` on the capped annulus (lane V)

`chartQ σ e b c w = Ψ ((σ, cos θ, sin θ, c), w)` for one smooth map `Ψ` on the open set
`U = {w ≠ 0, w/‖w‖ + e ≠ 0}`. The capped annulus `p₁ ≤ ‖w‖ ≤ p₂`, `‖w/‖w‖ − e‖ ≤ 3/4`, with parameters in the unit
ball, is a compact subset of `U` (as a continuous image of a compact set). So `D^i Ψ` (`i ≤ 2`) is bounded there,
and the Faà di Bruno bound (`norm_iteratedFDerivWithin_comp_le`) with the affine map `w ↦ (P, w)` gives the bound
for `chartQ`. Input for V6-c (FLOWCD_D_SPLIT_v2). Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- The joint chart map: parameters `(σ, α, β, c)` and `w`. -/
@[expose] def chartPsiJ (e : Pos d) (x : (ℝ × ℝ × ℝ × Pos d) × Pos d) : ℝ × Pos d × Pos d :=
  (‖x.2‖, x.1.1 • (x.1.2.1 • (‖x.2‖⁻¹ • x.2) - x.1.2.2.1 • hhFrame e (‖x.2‖⁻¹ • x.2) x.1.2.2.2),
    x.1.2.2.1 • (‖x.2‖⁻¹ • x.2) + x.1.2.1 • hhFrame e (‖x.2‖⁻¹ • x.2) x.1.2.2.2)

/-- Its domain. -/
@[expose] def chartPsiU (e : Pos d) : Set ((ℝ × ℝ × ℝ × Pos d) × Pos d) :=
  {x | x.2 ≠ 0 ∧ ‖x.2‖⁻¹ • x.2 + e ≠ 0}

theorem isOpen_chartPsiU (e : Pos d) : IsOpen (chartPsiU e) := by
  have h1 : IsOpen {x : (ℝ × ℝ × ℝ × Pos d) × Pos d | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hc : ContinuousOn (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => ‖x.2‖⁻¹ • x.2 + e)
      {x : (ℝ × ℝ × ℝ × Pos d) × Pos d | x.2 ≠ 0} := by
    intro x hx
    exact ((((continuous_norm.comp continuous_snd).continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul
      continuous_snd.continuousAt).add continuousAt_const).continuousWithinAt
  exact hc.isOpen_inter_preimage h1 (isOpen_ne_fun continuous_id continuous_const)

theorem contDiffOn_chartPsiJ (e : Pos d) : ContDiffOn ℝ 2 (chartPsiJ e) (chartPsiU e) := by
  intro x hx
  obtain ⟨hw, hne⟩ := hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hn : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => ‖x.2‖) x :=
    (contDiffAt_norm ℝ hw).comp x contDiffAt_snd
  have hinv := hn.inv (norm_ne_zero_iff.2 hw)
  have hu : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => ‖x.2‖⁻¹ • x.2) x := hinv.smul contDiffAt_snd
  have hue : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => ‖x.2‖⁻¹ • x.2 + e) x :=
    hu.add contDiffAt_const
  have hsq : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => ‖‖x.2‖⁻¹ • x.2 + e‖ ^ 2) x :=
    ((contDiffAt_norm ℝ hne).comp x hue).pow 2
  have hsq0 : ‖‖x.2‖⁻¹ • x.2 + e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hc : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => x.1.2.2.2) x :=
    contDiff_fst.snd.snd.snd.contDiffAt
  have hσ : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => x.1.1) x := contDiff_fst.fst.contDiffAt
  have hα : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => x.1.2.1) x :=
    contDiff_fst.snd.fst.contDiffAt
  have hβ : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => x.1.2.2.1) x :=
    contDiff_fst.snd.snd.fst.contDiffAt
  have hin := hue.inner ℝ hc
  have hh : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ × ℝ × Pos d) × Pos d => hhFrame e (‖x.2‖⁻¹ • x.2) x.1.2.2.2) x := by
    unfold hhFrame
    exact hc.sub (((contDiffAt_const.mul hin).div hsq hsq0).smul hue)
  unfold chartPsiJ
  exact hn.prodMk ((hσ.smul ((hα.smul hu).sub (hβ.smul hh))).prodMk ((hβ.smul hu).add (hα.smul hh)))

/-- The affine embedding `w ↦ (P, w)`: first derivative of norm `≤ 1`, second derivative `0`. -/
theorem norm_iteratedFDeriv_embed_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E) (w : Pos d)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun w : Pos d => (P, w)) w‖ ≤ 1 := by
  set L : Pos d →L[ℝ] E × Pos d := (0 : Pos d →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (Pos d)) with hL
  have hD : ∀ w', HasFDerivAt (fun w : Pos d => (P, w)) L w' := fun w' =>
    (hasFDerivAt_const P w').prodMk (hasFDerivAt_id w')
  have hfd : fderiv ℝ (fun w : Pos d => (P, w)) = fun _ => L := funext fun w' => (hD w').fderiv
  interval_cases j
  · rw [norm_iteratedFDeriv_one, hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [hL]
  · rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by norm_num)]
    simp

/-- **Uniform `C²` bounds for `chartQ`** on the capped annulus, uniform in `σ ∈ [-1,1]`, `b` and `‖c‖ ≤ 1`. -/
theorem chartQ_iter_bound (e : Pos d) (he : ‖e‖ = 1) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ σ : ℝ, |σ| ≤ 1 → ∀ b : ℝ, ∀ c : Pos d, ‖c‖ ≤ 1 → ∀ w : Pos d, p₁ ≤ ‖w‖ → ‖w‖ ≤ p₂ →
      ‖‖w‖⁻¹ • w - e‖ ≤ 3 / 4 → ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
        ‖iteratedFDeriv ℝ i (chartQ σ e b c) w‖ ≤ D ^ i := by
  set U := chartPsiU e
  have hU := isOpen_chartPsiU e
  have hΨ := contDiffOn_chartPsiJ e
  set φ : (ℝ × ℝ × ℝ × Pos d) × ℝ × Pos d → (ℝ × ℝ × ℝ × Pos d) × Pos d := fun y => (y.1, y.2.1 • y.2.2) with hφ
  set K := φ '' (Metric.closedBall (0 : ℝ × ℝ × ℝ × Pos d) 1 ×ˢ (Icc p₁ p₂ ×ˢ
    (Metric.sphere (0 : Pos d) 1 ∩ Metric.closedBall e (3 / 4)))) with hKdef
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((isCompact_sphere _ _).inter_right Metric.isClosed_closedBall))).image
      (continuous_fst.prodMk (continuous_snd.fst.smul continuous_snd.snd))
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨P, r, u⟩, ⟨-, ⟨hr1, -⟩, hu1, hu2⟩, rfl⟩
    have hr : 0 < r := hp₁.trans_le hr1
    rw [mem_sphere_zero_iff_norm] at hu1
    rw [Metric.mem_closedBall, dist_eq_norm] at hu2
    have hru : ‖r • u‖ = r := by rw [norm_smul, hu1, Real.norm_of_nonneg hr.le, mul_one]
    refine ⟨?_, ?_⟩
    · intro h0; rw [← norm_eq_zero, hru] at h0; exact hr.ne' h0
    · show ‖r • u‖⁻¹ • (r • u) + e ≠ 0
      rw [hru, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      intro h0
      have : u - e = (-2 : ℝ) • e := by rw [eq_neg_of_add_eq_zero_left h0]; module
      rw [this, norm_smul, he] at hu2
      norm_num at hu2
  have hb : ∀ i : ℕ, i ≤ 2 → ∃ C, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i (chartPsiJ e) U x‖ ≤ C := by
    intro i hi
    exact hK.exists_bound_of_continuousOn
      ((hΨ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hU.uniqueDiffOn).mono hKU)
  obtain ⟨C0, hC0⟩ := hb 0 (by norm_num)
  obtain ⟨C1, hC1⟩ := hb 1 (by norm_num)
  obtain ⟨C2, hC2⟩ := hb 2 le_rfl
  set C := max (max C0 C1) (max C2 0) with hCdef
  have hC : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCi : ∀ x ∈ K, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDerivWithin ℝ i (chartPsiJ e) U x‖ ≤ C := by
    intro x hx i hi
    interval_cases i
    · exact (hC0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hC1 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hC2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨max 1 (2 * C), le_max_left _ _, ?_⟩
  intro σ hσ b c hc w hw1 hw2 hcap i hi1 hi2
  set P : ℝ × ℝ × ℝ × Pos d := (σ, Real.cos (pairTheta 0 b), Real.sin (pairTheta 0 b), c) with hP
  set A : Pos d → (ℝ × ℝ × ℝ × Pos d) × Pos d := fun w => (P, w) with hA
  have hwp : 0 < ‖w‖ := hp₁.trans_le hw1
  have hAK : A w ∈ K := by
    refine ⟨(P, ‖w‖, ‖w‖⁻¹ • w), ⟨?_, ⟨hw1, hw2⟩, ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      simp only [hP, Prod.norm_def, Real.norm_eq_abs]
      exact max_le hσ (max_le (Real.abs_cos_le_one _) (max_le (Real.abs_sin_le_one _) hc))
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwp.ne']
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hcap
    · simp only [hφ, hA, smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  set s := A ⁻¹' U with hs
  have hAc : Continuous A := continuous_const.prodMk continuous_id
  have hso : IsOpen s := hU.preimage hAc
  have hws : w ∈ s := hKU hAK
  have hcomp : chartQ σ e b c = chartPsiJ e ∘ fun x => (P, id x) := rfl
  have hFdB := norm_iteratedFDerivWithin_comp_le (n := i) (N := 2) hΨ
    ((contDiff_const.prodMk contDiff_id).contDiffOn (s := s)) (by exact_mod_cast hi2) hU.uniqueDiffOn
    hso.uniqueDiffOn (fun w' hw' => hw') hws (C := C) (D := 1)
    (fun j hj => hCi _ hAK j (hj.trans hi2))
    (fun j hj1 hj2 => by
      rw [one_pow, iteratedFDerivWithin_of_isOpen j hso hws]
      exact norm_iteratedFDeriv_embed_le P w j hj1 (hj2.trans hi2))
  rw [← hcomp, iteratedFDerivWithin_of_isOpen i hso hws, one_pow, mul_one] at hFdB
  refine hFdB.trans ?_
  have hfac : (i.factorial : ℝ) ≤ 2 := by
    interval_cases i <;> norm_num
  calc (i.factorial : ℝ) * C ≤ 2 * C := mul_le_mul_of_nonneg_right hfac hC
    _ ≤ max 1 (2 * C) := le_max_right _ _
    _ ≤ max 1 (2 * C) ^ i := le_self_pow₀ (le_max_left _ _) (by omega)

end KineticRiesz.Impl.LaneV
