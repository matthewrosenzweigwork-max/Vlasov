module

public import KineticRiesz.Impl.LaneA.ThClassPoly
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# th:class TC-17a layer 5 (author A): the real iterated derivative is the real part of the complex one

For a real angle `α` with `x - O_α x' ≠ 0`,
`D^j_{(u,v)} K_s(x - O_α x' + u - O_α v)|_{0} m = Re (D^j 𝔊 (ια, 0) (ι₂ m₁, …, ι₂ m_j))`,
where `ι₂ (u, v) = (0, (ι u, ι v))` and `Re` is taken coordinatewise. This is the restriction step (L4) of eq:strip.
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz

variable {d : ℕ}

/-- Complexification `Pos d → ℂ^d` as a real-linear map. -/
noncomputable def cιL : Pos d →L[ℝ] (Fin d → ℂ) :=
  (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

theorem cιL_apply (x : Pos d) : cιL x = cι x := rfl

/-- Coordinatewise real part `ℂ^d → Pos d`. -/
noncomputable def reL : (Fin d → ℂ) →L[ℝ] Pos d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))

theorem reL_cι (x : Pos d) : reL (cι x) = x := by
  ext i; simp [reL, cι]

/-- The real-linear embedding `(u, v) ↦ (0, (ι u, ι v))`. -/
noncomputable def embL (q : ℕ) : Pos d × Pos d →L[ℝ] (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) :=
  (ContinuousLinearMap.inr ℝ (Fin q → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
    ((cιL : Pos d →L[ℝ] (Fin d → ℂ)).prodMap cιL)

theorem embL_apply (q : ℕ) (uv : Pos d × Pos d) : embL q uv = (0, (cι uv.1, cι uv.2)) := rfl

theorem norm_embL_le (q : ℕ) (uv : Pos d × Pos d) : ‖embL q uv‖ ≤ ‖uv‖ := by
  rw [embL_apply, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_zero]
  exact max_le ((norm_nonneg _).trans (le_max_left _ _)) (max_le ((norm_cι_le _).trans (le_max_left _ _))
    ((norm_cι_le _).trans (le_max_right _ _)))

/-- (L4) The real `j`-th derivative in `(u,v)` at `0` is the real part of the complex one of `𝔊` at `(ια, 0)`. -/
theorem iteratedFDeriv_real_eq (s : ℝ) (hs : 0 ≤ s) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ)
    (hp : x - planeRotation q hq α x' ≠ 0) (j : ℕ) (m : Fin j → Pos d × Pos d) :
    iteratedFDeriv ℝ j (fun uv : Pos d × Pos d =>
        rieszForce s (x - planeRotation q hq α x' + uv.1 - planeRotation q hq α uv.2)) 0 m =
      reL (iteratedFDeriv ℂ j (cG s q hq x x') ((fun l => (α l : ℂ)), 0) (fun i => embL q (m i))) := by
  set a : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := ((fun l => (α l : ℂ)), 0) with ha
  have hca : ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') a :=
    (cG_polydisc s hs q hq x x' α hp (r := 0) (by norm_num) (by rw [zero_mul]; positivity) a
      (by simp [ha])).1
  set f₁ : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) → (Fin d → ℂ) := fun w => cG s q hq x x' (a + w)
    with hf₁
  have hfun : (fun uv : Pos d × Pos d =>
      rieszForce s (x - planeRotation q hq α x' + uv.1 - planeRotation q hq α uv.2)) =
      reL ∘ (f₁ ∘ embL q) := by
    funext uv
    have e : a + embL q uv = ((fun l => (α l : ℂ)), (cι uv.1, cι uv.2)) := by
      rw [embL_apply, ha]; simp
    simp only [Function.comp_apply, hf₁, e, cG_real, reL_cι]
  have hjn : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcaR : ContDiffAt ℝ (⊤ : ℕ∞) (cG s q hq x x') (a + 0) := by
    rw [add_zero]; exact hca.restrict_scalars ℝ
  have hf₁at : ∀ w, ContDiffAt ℝ (⊤ : ℕ∞) (cG s q hq x x') (a + w) → ContDiffAt ℝ (⊤ : ℕ∞) f₁ w :=
    fun w hw => hw.comp w (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hUo, h0U, hUc⟩ : ∃ U : Set ((Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))),
      IsOpen U ∧ (0 : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) ∈ U ∧ ContDiffOn ℝ (j : ℕ∞) f₁ U := by
    refine ⟨{w | ContDiffAt ℝ (j : ℕ∞) f₁ w}, ?_, (hf₁at 0 hcaR).of_le hjn, fun w hw =>
      (show ContDiffAt ℝ (j : ℕ∞) f₁ w from hw).contDiffWithinAt⟩
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    exact (ContDiffAt.eventually hw (by simp))
  have hU' : IsOpen ((embL q : Pos d × Pos d →L[ℝ] _) ⁻¹' U) := hUo.preimage (embL q).continuous
  have h0U' : (0 : Pos d × Pos d) ∈ (embL q : Pos d × Pos d →L[ℝ] _) ⁻¹' U := by
    simp only [Set.mem_preimage, map_zero]; exact h0U
  have hcomp : ContDiffAt ℝ (j : ℕ∞) (f₁ ∘ embL q) 0 := by
    have : ContDiffAt ℝ (j : ℕ∞) f₁ (embL q 0) := by
      rw [map_zero]; exact (hUc 0 h0U).contDiffAt (hUo.mem_nhds h0U)
    exact this.comp 0 (embL q).contDiff.contDiffAt
  have s1 : iteratedFDeriv ℝ j (reL ∘ (f₁ ∘ embL q)) 0 =
      reL.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f₁ ∘ embL q) 0) :=
    reL.iteratedFDeriv_comp_left hcomp le_rfl
  have s2 : iteratedFDeriv ℝ j (f₁ ∘ embL q) 0 =
      (iteratedFDeriv ℝ j f₁ 0).compContinuousLinearMap fun _ => embL q := by
    rw [← iteratedFDerivWithin_of_isOpen j hU' h0U']
    rw [(embL q).iteratedFDerivWithin_comp_right hUc
      hUo.uniqueDiffOn hU'.uniqueDiffOn (by rw [map_zero]; exact h0U) le_rfl]
    rw [map_zero, iteratedFDerivWithin_of_isOpen j hUo h0U]
  have s3 : iteratedFDeriv ℝ j f₁ 0 = iteratedFDeriv ℝ j (cG s q hq x x') (a + 0) :=
    iteratedFDeriv_comp_add_left j a 0
  have s4 : iteratedFDeriv ℝ j (cG s q hq x x') a =
      (iteratedFDeriv ℂ j (cG s q hq x x') a).restrictScalars ℝ :=
    ((hca.of_le hjn).restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
  rw [hfun, s1, s2, s3, add_zero, s4]
  rfl

end KineticRiesz.Impl.LaneA.ThClassStrip
