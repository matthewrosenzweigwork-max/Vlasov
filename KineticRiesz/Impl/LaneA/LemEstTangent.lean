module

public import KineticRiesz.Impl.LaneA.LemEstRot
public import KineticRiesz.Impl.LaneE.SingIBP
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# lem:est LE-3a, part 2: the field of an invariant density has no tangential part (l.3970-3973)

"The field is radial in each plane." With `J_j y = (-y_b) e_a + y_a e_b` the generator of the rotations in the `j`-th
plane (`a = 2j`, `b = 2j+1`), and `ρ` a `C¹`, compactly supported spatial density that is invariant under these rotations,
`⟨F[g](x), J_j x⟩ = 0`, where `F[g] = -∫ g_s(y) ∇ρ(x - y) dy`. Proof: invariance gives `Dρ(w)(J w) = 0`, so the integrand
becomes `g_s(y) Dρ(x - y)(J y)`, the `θ`-derivative at `0` of `Θ(θ) = ∫ g_s(y) ρ(x - O_θ y) dy`, which is constant
(change of variables, `g_s` radial). Differentiation under the integral uses the domination `|g_s| M 4|y| 1_{|y| ≤ |x|+R}`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA.LemEst

open Set MeasureTheory Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE.X5a

variable {d q : ℕ}

/-- First coordinate of the `j`-th plane. -/
def ixA (hq : 2 * q ≤ d) (j : Fin q) : Fin d := ⟨2 * j.val, by omega⟩

/-- Second coordinate of the `j`-th plane. -/
def ixB (hq : 2 * q ≤ d) (j : Fin q) : Fin d := ⟨2 * j.val + 1, by omega⟩

/-- Rotation generator in the `j`-th plane. -/
noncomputable def jvec (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : Pos d :=
  (-(y.ofLp (ixB hq j))) • EuclideanSpace.single (ixA hq j) (1 : ℝ) +
    (y.ofLp (ixA hq j)) • EuclideanSpace.single (ixB hq j) (1 : ℝ)

/-- Projection onto the `j`-th plane. -/
noncomputable def pvec (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : Pos d :=
  (y.ofLp (ixA hq j)) • EuclideanSpace.single (ixA hq j) (1 : ℝ) +
    (y.ofLp (ixB hq j)) • EuclideanSpace.single (ixB hq j) (1 : ℝ)

theorem ixA_ne_ixB (hq : 2 * q ≤ d) (j : Fin q) : ixA hq j ≠ ixB hq j := by
  intro h; simp only [ixA, ixB, Fin.mk.injEq] at h; omega

theorem continuous_coord (c : Fin d) : Continuous (fun y : Pos d => y.ofLp c) :=
  (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).continuous

theorem continuous_jvec (hq : 2 * q ≤ d) (j : Fin q) : Continuous (jvec hq j) :=
  ((continuous_coord _).neg.smul continuous_const).add ((continuous_coord _).smul continuous_const)

theorem continuous_pvec (hq : 2 * q ≤ d) (j : Fin q) : Continuous (pvec hq j) :=
  ((continuous_coord _).smul continuous_const).add ((continuous_coord _).smul continuous_const)

theorem jvec_sub (hq : 2 * q ≤ d) (j : Fin q) (u w : Pos d) :
    jvec hq j (u - w) = jvec hq j u - jvec hq j w := by
  simp only [jvec, PiLp.sub_apply, neg_sub, sub_smul, neg_smul]
  abel

theorem norm_single_smul_le (c : Fin d) (y : Pos d) (c' : Fin d) :
    ‖(y.ofLp c) • EuclideanSpace.single c' (1 : ℝ)‖ ≤ ‖y‖ := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  exact PiLp.norm_apply_le y c

theorem norm_jvec_le (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : ‖jvec hq j y‖ ≤ 2 * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(-(y.ofLp (ixB hq j))) • EuclideanSpace.single (ixA hq j) (1 : ℝ)‖ ≤ ‖y‖ := by
    rw [neg_smul, norm_neg]; exact norm_single_smul_le _ _ _
  linarith [norm_single_smul_le (ixA hq j) y (ixB hq j)]

theorem norm_pvec_le (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : ‖pvec hq j y‖ ≤ 2 * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  linarith [norm_single_smul_le (ixA hq j) y (ixA hq j), norm_single_smul_le (ixB hq j) y (ixB hq j)]

/-- `O_θ y = y + (cos θ - 1) P y + sin θ J y` for the rotation by `θ` in the `j`-th plane only. -/
theorem planeRotation_single (hq : 2 * q ≤ d) (j : Fin q) (θ : ℝ) (y : Pos d) :
    planeRotation q hq (Pi.single j θ) y =
      y + (Real.cos θ - 1) • pvec hq j y + Real.sin θ • jvec hq j y := by
  ext c
  simp only [pvec, jvec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    ixA, ixB]
  by_cases hc : 2 * q ≤ c.val
  · rw [LaneF.planeRotation_rest q hq _ _ c hc]
    have h1 : c ≠ ⟨2 * j.val, by omega⟩ := by intro h; rw [h] at hc; simp at hc; omega
    have h2 : c ≠ ⟨2 * j.val + 1, by omega⟩ := by intro h; rw [h] at hc; simp at hc; omega
    simp [h1, h2]
  · replace hc : c.val < 2 * q := not_le.1 hc
    obtain ⟨k, hk | hk⟩ : ∃ k : Fin q, c = ⟨2 * k.val, by have := k.isLt; omega⟩ ∨
        c = ⟨2 * k.val + 1, by have := k.isLt; omega⟩ := by
      refine ⟨⟨c.val / 2, by omega⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one c.val with h | h
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    · rw [hk, LaneF.planeRotation_even]
      by_cases hkj : k = j
      · subst hkj
        have hne : (⟨2 * k.val, by omega⟩ : Fin d) ≠ ⟨2 * k.val + 1, by omega⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        simp [hne]; ring
      · have h1 : (⟨2 * k.val, by omega⟩ : Fin d) ≠ ⟨2 * j.val, by omega⟩ := by
          intro h; apply hkj; ext; simp only [Fin.mk.injEq] at h; omega
        have h2 : (⟨2 * k.val, by omega⟩ : Fin d) ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        simp [h1, h2, hkj]
    · rw [hk, LaneF.planeRotation_odd]
      by_cases hkj : k = j
      · subst hkj
        have hne : (⟨2 * k.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * k.val, by omega⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        simp [hne]; ring
      · have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * j.val, by omega⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        have h2 : (⟨2 * k.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; apply hkj; ext; simp only [Fin.mk.injEq] at h; omega
        simp [h1, h2, hkj]

theorem hasDerivAt_rotCurve (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) (θ : ℝ) :
    HasDerivAt (fun θ => planeRotation q hq (Pi.single j θ) y)
      ((-Real.sin θ) • pvec hq j y + Real.cos θ • jvec hq j y) θ := by
  have e : (fun θ => planeRotation q hq (Pi.single j θ) y) =
      fun θ => y + (Real.cos θ - 1) • pvec hq j y + Real.sin θ • jvec hq j y :=
    funext fun θ => planeRotation_single hq j θ y
  rw [e]
  have h1 := (((Real.hasDerivAt_cos θ).sub_const 1).smul_const (pvec hq j y)).const_add y
  exact h1.add ((Real.hasDerivAt_sin θ).smul_const (jvec hq j y))

/-- Invariance of a differentiable `ρ` under the rotations of the `j`-th plane gives `Dρ(w)(J w) = 0`. -/
theorem fderiv_jvec_eq_zero (hq : 2 * q ≤ d) (j : Fin q) {ρ : Pos d → ℝ} (hρ : Differentiable ℝ ρ)
    (hinv : ∀ θ w, ρ (planeRotation q hq (Pi.single j θ) w) = ρ w) (w : Pos d) :
    fderiv ℝ ρ w (jvec hq j w) = 0 := by
  have h0 : planeRotation q hq (Pi.single j 0) w = w := by
    rw [planeRotation_single]; simp
  have hd := (hρ (planeRotation q hq (Pi.single j 0) w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_rotCurve hq j w 0)
  simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add, h0] at hd
  have hc : (ρ ∘ fun θ => planeRotation q hq (Pi.single j θ) w) = fun _ => ρ w :=
    funext fun θ => hinv θ w
  rw [hc] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem continuous_planeRotation' (hq : 2 * q ≤ d) (α : Fin q → ℝ) :
    Continuous (planeRotation q hq α : Pos d → Pos d) :=
  (rotLIE q hq α).continuous

theorem inner_jvec (hq : 2 * q ≤ d) (j : Fin q) (w x : Pos d) :
    inner ℝ w (jvec hq j x) = x.ofLp (ixA hq j) * w.ofLp (ixB hq j) - x.ofLp (ixB hq j) * w.ofLp (ixA hq j) := by
  simp only [jvec, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real]
  ring

/-- **LE-3a(2), core.** For `ρ ∈ C¹_c`, `∫ g_s(y) Dρ(x - y)(J y) dy = 0` (the `θ`-derivative at `0` of the constant
`θ ↦ ∫ g_s(y) ρ(x - O_θ y) dy`). No invariance of `ρ` is needed here. -/
theorem integral_pot_fderiv_jvec {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hq : 2 * q ≤ d) (j : Fin q)
    {ρ : Pos d → ℝ} (hρ : ContDiff ℝ 1 ρ) (hsupp : HasCompactSupport ρ) (x : Pos d) :
    ∫ y, rieszPotential s y * fderiv ℝ ρ (x - y) (jvec hq j y) = 0 := by
  set P : Pos d → ℝ := rieszPotential s with hPdef
  have hP : LocallyIntegrable P := KineticRiesz.Impl.LaneE.SingIBP.locallyIntegrable_rieszPotential hs0 hsd
  have hPm : Measurable P := KineticRiesz.Impl.LaneD.FieldConv.measurable_rieszPotential s
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hcf : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hcf.bounded_above_of_compact_support (hsupp.fderiv (𝕜 := ℝ))
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  set K : Set (Pos d) := closedBall 0 (‖x‖ + r) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hgeo : ∀ θ y, x - planeRotation q hq (Pi.single j θ) y ∈ tsupport ρ → y ∈ K := by
    intro θ y hy
    have h1 := hr hy
    rw [mem_closedBall_zero_iff] at h1
    rw [hK, mem_closedBall_zero_iff, ← LaneF.norm_planeRotation q hq (Pi.single j θ) y]
    have : planeRotation q hq (Pi.single j θ) y = x - (x - planeRotation q hq (Pi.single j θ) y) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  set F : ℝ → Pos d → ℝ := fun θ y => P y * ρ (x - planeRotation q hq (Pi.single j θ) y) with hF
  set V : ℝ → Pos d → Pos d := fun θ y => -((-Real.sin θ) • pvec hq j y + Real.cos θ • jvec hq j y) with hV
  set F' : ℝ → Pos d → ℝ := fun θ y =>
    P y * fderiv ℝ ρ (x - planeRotation q hq (Pi.single j θ) y) (V θ y) with hF'
  have hcont_arg : ∀ θ, Continuous (fun y => x - planeRotation q hq (Pi.single j θ) y) := fun θ =>
    continuous_const.sub (continuous_planeRotation' hq _)
  have hVc : ∀ θ, Continuous (V θ) := fun θ => by
    simp only [hV]
    exact (((continuous_pvec hq j).const_smul (-Real.sin θ)).add ((continuous_jvec hq j).const_smul (Real.cos θ))).neg
  have hVb : ∀ θ y, ‖V θ y‖ ≤ 4 * ‖y‖ := by
    intro θ y
    simp only [hV, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have h1 := mul_le_mul (Real.abs_sin_le_one θ) (norm_pvec_le hq j y) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul (Real.abs_cos_le_one θ) (norm_jvec_le hq j y) (norm_nonneg _) zero_le_one
    linarith
  set bound : Pos d → ℝ := K.indicator (fun y => ‖P y‖ * (M * (4 * ‖y‖))) with hbound
  have hbi : Integrable bound := by
    rw [hbound, integrable_indicator_iff measurableSet_closedBall]
    have hPK : IntegrableOn (fun y => ‖P y‖) K := (hP.integrableOn_isCompact hKc).norm
    exact hPK.mul_continuousOn
      (continuous_const.mul (continuous_const.mul continuous_norm)).continuousOn hKc
  have hFi : Integrable (F 0) := by
    have e : F 0 = K.indicator (F 0) := by
      funext y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        simp only [hF]
        have : ρ (x - planeRotation q hq (Pi.single j 0) y) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hy (hgeo 0 y h))
        rw [this, mul_zero]
    rw [e, integrable_indicator_iff measurableSet_closedBall]
    exact (hP.integrableOn_isCompact hKc).mul_continuousOn (hρ.continuous.comp (hcont_arg 0)).continuousOn hKc
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (x₀ := (0 : ℝ))
    (bound := bound) (F' := F') univ_mem
    (Eventually.of_forall fun θ => (hPm.mul (hρ.continuous.comp (hcont_arg θ)).measurable).aestronglyMeasurable)
    hFi
    ((hPm.mul ((hcf.comp (hcont_arg 0)).clm_apply (hVc 0)).measurable).aestronglyMeasurable)
    (ae_of_all _ fun y θ _ => by
      by_cases hy : y ∈ K
      · rw [hbound, indicator_of_mem hy, hF', norm_mul]
        gcongr
        exact ((fderiv ℝ ρ _).le_opNorm _).trans (mul_le_mul (hM _) (hVb θ y) (norm_nonneg _)
          ((norm_nonneg _).trans (hM 0)))
      · rw [hbound, indicator_of_notMem hy, hF']
        have : fderiv ℝ ρ (x - planeRotation q hq (Pi.single j θ) y) = 0 := by
          by_contra hne
          exact hy (hgeo θ y (support_fderiv_subset ℝ hne))
        simp [this])
    hbi
    (ae_of_all _ fun y θ _ => by
      have h2 := (hasDerivAt_rotCurve hq j y θ).const_sub x
      exact ((hρd _).hasFDerivAt.comp_hasDerivAt θ h2).const_mul (P y))
  have hconst : (fun θ => ∫ y, F θ y) = fun _ => ∫ y, P y * ρ (x - y) := by
    funext θ
    simp only [hF]
    rw [← integral_comp_rot q hq (Pi.single j θ) (fun y => P y * ρ (x - y))]
    simp only [hPdef, rieszPotential_rot]
  rw [hconst] at hd
  have h0 := hd.2.unique (hasDerivAt_const (0 : ℝ) _)
  have hR0 : ∀ y, planeRotation q hq (Pi.single j 0) y = y := fun y => by
    rw [planeRotation_single]; simp
  have e2 : (fun y => F' 0 y) = fun y => -(rieszPotential s y * fderiv ℝ ρ (x - y) (jvec hq j y)) := by
    funext y
    simp only [hF', hV, hR0, Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add, map_neg,
      mul_neg, hPdef]
  rw [e2, integral_neg, neg_eq_zero] at h0
  exact h0

/-- **LE-3a(2).** The smooth field of a density whose spatial density is `C¹_c` and invariant under the rotations of
the `j`-th plane has no tangential part in that plane: `⟨F[g](x), J_j x⟩ = 0`. -/
theorem inner_rieszFieldSmooth_jvec {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hq : 2 * q ≤ d) (j : Fin q)
    {g : Phase d → ℝ} (hρ : ContDiff ℝ 1 (spatialDensity g)) (hsupp : HasCompactSupport (spatialDensity g))
    (hinv : ∀ θ w, spatialDensity g (planeRotation q hq (Pi.single j θ) w) = spatialDensity g w) (x : Pos d) :
    inner ℝ (rieszFieldSmooth s g x) (jvec hq j x) = 0 := by
  simp only [rieszFieldSmooth, inner_neg_left, neg_eq_zero]
  by_cases hint : Integrable (fun y => rieszPotential s y • gradient (spatialDensity g) (x - y))
  · rw [real_inner_comm, ← integral_inner hint]
    rw [← integral_pot_fderiv_jvec hs0 hsd hq j hρ hsupp x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [real_inner_smul_right]
    rw [real_inner_comm]
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
    have e : jvec hq j x = jvec hq j (x - y) + jvec hq j y := by rw [jvec_sub]; abel
    rw [e, map_add, fderiv_jvec_eq_zero hq j (hρ.differentiable one_ne_zero) hinv, zero_add]
  · rw [integral_undef hint, inner_zero_left]

end KineticRiesz.Impl.LaneA.LemEst
