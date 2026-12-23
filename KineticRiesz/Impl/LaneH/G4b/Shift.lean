module

public import KineticRiesz.Impl.LaneH.RemStab.Transport
public import KineticRiesz.Impl.LaneH.ScaleField
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Lane H checked helper: lem:gavg node G4b-1 (Galilean shift and parabolic scaling, l.7735-7736)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: G4b-2/G4b-4 (`idealMajorant_of_local_stab`, interface 6a8a5e97).
* `hasDerivWithinAt_along_of_space`: chain rule `d/dt f(t, γ t) = Df_t(γ t)(γ' - E)` for `f` solving `∂_t f = -Df(E)`
  with only spatial `C²` regularity, uniform bounds, pointwise time continuity (the regularity of `IsPerturbedRieszSol`).
  It generalizes the staged RS3 `RemStab.const_along_of_space` (same proof, provenance: Transport.lean 36138461).
* `frameScale ℓ c p f u (y, w) = ℓ^d f(uℓ, ℓ(y + c/ℓ + u p), w + p)`: the component in the moving frame of `(c, p)`,
  in the variables `x/ℓ, t/ℓ` (eq:ideal l.7726-7731; the same normalization as `IdealMajorant` field 5).
* `frameScale_hasDerivWithinAt`: if `f` solves the transport equation with phase field `(v, V t x)` on `[a,b]`, then
  `frameScale` solves it on `[a/ℓ, b/ℓ]` with field `(w, ℓ V(uℓ, ℓ(y + c/ℓ + u p)))` (no fictitious force: the frame moves
  at constant velocity). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology Asymptotics KineticRiesz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open KineticRiesz.Impl.LaneH.RemStab (taylor1_le)

/-- Chain rule along a curve for solutions of `∂_t f = -Df(E)` with spatial `C²` regularity only. -/
theorem hasDerivWithinAt_along_of_space {f : ℝ → F → ℝ} {a b : ℝ} {E : ℝ → F → F} {γ : ℝ → F}
    {M1 M2 : ℝ} {u : ℝ} (hu : u ∈ Icc a b) {w : F}
    (hf2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (f t))
    (hM1 : ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ M1)
    (hM2 : ∀ t ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ 2 (f t) y‖ ≤ M2)
    (hcont : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    (hγ : HasDerivWithinAt γ w (Icc a b) u) :
    HasDerivWithinAt (fun t => f t (γ t)) (fderiv ℝ (f u) (γ u) (w - E u (γ u))) (Icc a b) u := by
  set z := γ u
  set v := w
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 u hu z)
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 u hu z)
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  set ε' := min 1 (ε / (4 * (M1 + 1)))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'M : M1 * ε' ≤ ε / 4 ∧ ε' ≤ ε / 4 := by
    have h1 : ε' ≤ ε / (4 * (M1 + 1)) := min_le_right _ _
    have h2 : ε' * (4 * (M1 + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at h1
    constructor <;> nlinarith
  set V := (‖v‖ + 1) ^ 2
  have hV : 1 ≤ V := by simp only [V]; nlinarith [norm_nonneg v]
  set r := ε / (16 * (M2 + 1) * V)
  have hr : 0 < r := by positivity
  have hrM : 2 * M2 * r * ‖v‖ ^ 2 ≤ ε / 8 := by
    have hv2 : ‖v‖ ^ 2 ≤ V := by simp only [V]; nlinarith [norm_nonneg v]
    have : r * (16 * (M2 + 1) * V) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 2 * M2 * r)]
  set ρ := ε / (4 * (M2 + 1) * V)
  have hρ : 0 < ρ := by positivity
  -- eventual facts
  have Aγ := (hasDerivWithinAt_iff_isLittleO.1 hγ)
  rw [isLittleO_iff] at Aγ
  have Bf := (hasDerivWithinAt_iff_isLittleO.1 (heq u hu z))
  rw [isLittleO_iff] at Bf
  have C1 := (hcont z u hu).tendsto.eventually
    (Metric.ball_mem_nhds (f u z) (by positivity : (0 : ℝ) < r * ε / 16))
  have C2 := (hcont (z + r • v) u hu).tendsto.eventually
    (Metric.ball_mem_nhds (f u (z + r • v)) (by positivity : (0 : ℝ) < r * ε / 16))
  have Dρ : ∀ᶠ h in 𝓝[Icc a b] u, |h - u| < ρ := by
    have : ∀ᶠ h in 𝓝 u, |h - u| < ρ := by
      have := Metric.ball_mem_nhds u hρ
      filter_upwards [this] with h hh
      simpa [Real.dist_eq] using hh
    exact nhdsWithin_le_nhds this
  filter_upwards [Aγ hε', Bf hε', C1, C2, Dρ, self_mem_nhdsWithin] with h hA hB hC1 hC2 hD hh
  simp only [Real.norm_eq_abs] at hA hB ⊢
  simp only [Real.dist_eq] at hC1 hC2
  set δ := |h - u|
  -- the four terms
  have hγd : ‖γ h - z‖ ≤ (‖v‖ + 1) * δ := by
    have : ‖γ h - z‖ ≤ ‖γ h - z - (h - u) • v‖ + ‖(h - u) • v‖ := by
      calc ‖γ h - z‖ = ‖(γ h - z - (h - u) • v) + (h - u) • v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg v, abs_nonneg (h - u)]
  have T1 := taylor1_le (hf2 h hh) (hM2 h hh) z (γ h)
  have T2 : |fderiv ℝ (f h) z (γ h - z - (h - u) • v)| ≤ M1 * (ε' * δ) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (f h) z).le_opNorm _).trans
      (mul_le_mul (hM1 h hh z) hA (norm_nonneg _) hM1')
  have Th := taylor1_le (hf2 h hh) (hM2 h hh) z (z + r • v)
  have Tu := taylor1_le (hf2 u hu) (hM2 u hu) z (z + r • v)
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, map_smul,
    smul_eq_mul] at Th Tu
  have T3 : |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ ε / 4 := by
    have key : r * |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ r * ε / 8 + 2 * M2 * (r * ‖v‖) ^ 2 := by
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
      have e : r * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v) =
          (f h (z + r • v) - f u (z + r • v)) - (f h z - f u z) -
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v) +
          (f u (z + r • v) - f u z - r * fderiv ℝ (f u) z v) := by ring
      rw [e]
      have := abs_sub (f h (z + r • v) - f u (z + r • v)) (f h z - f u z)
      have h1 := abs_add_le ((f h (z + r • v) - f u (z + r • v)) - (f h z - f u z) -
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v))
        (f u (z + r • v) - f u z - r * fderiv ℝ (f u) z v)
      have h2 := abs_sub ((f h (z + r • v) - f u (z + r • v)) - (f h z - f u z))
          (f h (z + r • v) - f h z - r * fderiv ℝ (f h) z v)
      have hM2h : M2 * (r * ‖v‖) ^ 2 ≥ 0 := by positivity
      linarith
    have : 2 * M2 * (r * ‖v‖) ^ 2 = r * (2 * M2 * r * ‖v‖ ^ 2) := by ring
    rw [this] at key
    have key2 : r * |fderiv ℝ (f h) z v - fderiv ℝ (f u) z v| ≤ r * (ε / 4) := by nlinarith
    exact le_of_mul_le_mul_left key2 hr
  -- assemble
  have e : f h (γ h) - f u z - (h - u) • fderiv ℝ (f u) z (v - E u z) =
      (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z)) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v) +
      (h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v) +
      (f h z - f u z - (h - u) • -(fderiv ℝ (f u) z (E u z))) := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  rw [e]
  have hT1 : M2 * ‖γ h - z‖ ^ 2 ≤ ε / 4 * δ := by
    have h1 : ‖γ h - z‖ ^ 2 ≤ V * δ ^ 2 := by
      calc ‖γ h - z‖ ^ 2 ≤ ((‖v‖ + 1) * δ) ^ 2 := by gcongr
        _ = V * δ ^ 2 := by ring
    have h2 : M2 * (V * δ) ≤ ε / 4 := by
      have : δ ≤ ρ := hD.le
      have h3 : ρ * (4 * (M2 + 1) * V) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ M2 * V)]
    have hδ0 : 0 ≤ δ := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 hM2', mul_le_mul_of_nonneg_right h2 hδ0]
  have hT3 : |(h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v)| ≤ ε / 4 * δ := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right T3 (abs_nonneg _)
  have hsum := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v) + (h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v))
    (f h z - f u z - (h - u) • -(fderiv ℝ (f u) z (E u z)))
  have hsum2 := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z) +
      fderiv ℝ (f h) z (γ h - z - (h - u) • v)) ((h - u) * (fderiv ℝ (f h) z v - fderiv ℝ (f u) z v))
  have hsum3 := abs_add_le (f h (γ h) - f h z - fderiv ℝ (f h) z (γ h - z))
      (fderiv ℝ (f h) z (γ h - z - (h - u) • v))
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have p1 := mul_le_mul_of_nonneg_right hε'M.1 hδ0
  have p2 := mul_le_mul_of_nonneg_right hε'M.2 hδ0
  linarith [hsum, hsum2, hsum3, T1, hT1, T2, p1, hT3, hB, p2]

variable {d : ℕ}

/-- the component in the moving frame of `(c, p)` in scaled variables: `ℓ^d f(uℓ, ℓ(y + c/ℓ + u p), w + p)` -/
@[expose] noncomputable def frameScale (ℓ : ℝ) (c p : Pos d) (f : ℝ → Phase d → ℝ) (u : ℝ) (z : Phase d) : ℝ :=
  ℓ ^ d * f (u * ℓ) (ℓ • (z.1 + ℓ⁻¹ • c + u • p), z.2 + p)

theorem smul_frame_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (c p y : Pos d) (u : ℝ) :
    ℓ • (y + ℓ⁻¹ • c + u • p) = ℓ • y + c + (u * ℓ) • p := by
  rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, smul_smul, mul_comm ℓ u]

/-- the spatial derivative of `frameScale`: `D(frameScale)(z)(a, b) = ℓ^d Df(A z)(ℓ a, b)` -/
theorem hasFDerivAt_frameScale {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) {f : ℝ → Phase d → ℝ} (u : ℝ)
    (hd : Differentiable ℝ (f (u * ℓ))) (z : Phase d) :
    HasFDerivAt (frameScale ℓ c p f u)
      ((ℓ ^ d) • (fderiv ℝ (f (u * ℓ)) (ℓ • z.1 + c + (u * ℓ) • p, z.2 + p)).comp
        ((ℓ • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
          (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))) z := by
  set Lm := (ℓ • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  have hA : HasFDerivAt (fun z : Phase d => (ℓ • z.1 + c + (u * ℓ) • p, z.2 + p)) Lm z := by
    have h := (Lm.hasFDerivAt (x := z)).add_const ((c + (u * ℓ) • p, p) : Phase d)
    convert h using 1
    funext z'
    simp only [Lm, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_add_mk, add_assoc]
  have hcomp := ((hd _).hasFDerivAt.comp z hA).const_smul (ℓ ^ d)
  have hfun : frameScale ℓ c p f u =
      fun z : Phase d => (ℓ ^ d) • f (u * ℓ) (ℓ • z.1 + c + (u * ℓ) • p, z.2 + p) := by
    funext z'
    simp only [frameScale, smul_frame_eq hℓ, smul_eq_mul]
  rw [hfun]
  exact hcomp

/-- G4b-1: the moving-frame, rescaled component solves the transport equation with field `ℓ V(uℓ, ·)`. -/
theorem frameScale_hasDerivWithinAt {f : ℝ → Phase d → ℝ} {a b ℓ : ℝ} (hℓ : 0 < ℓ)
    {V : ℝ → Pos d → Pos d} {M1 M2 : ℝ}
    (hf2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (f t))
    (hM1 : ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ M1)
    (hM2 : ∀ t ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ 2 (f t) y‖ ≤ M2)
    (hcont : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, V t z.1))) (Icc a b) t)
    (c p : Pos d) {u : ℝ} (hu : u ∈ Icc (a / ℓ) (b / ℓ)) (z : Phase d) :
    HasDerivWithinAt (fun u' => frameScale ℓ c p f u' z)
      (-(fderiv ℝ (frameScale ℓ c p f u) z
        (z.2, ℓ • V (u * ℓ) (ℓ • (z.1 + ℓ⁻¹ • c + u • p))))) (Icc (a / ℓ) (b / ℓ)) u := by
  have hmaps : MapsTo (fun u' : ℝ => u' * ℓ) (Icc (a / ℓ) (b / ℓ)) (Icc a b) := by
    intro x hx
    exact ⟨(div_le_iff₀ hℓ).1 hx.1, (le_div_iff₀ hℓ).1 hx.2⟩
  have hu' : u * ℓ ∈ Icc a b := hmaps hu
  set Γ : ℝ → Phase d := fun t => (ℓ • z.1 + c + t • p, z.2 + p) with hΓ
  have hΓd : HasDerivWithinAt Γ ((p, 0) : Phase d) (Icc a b) (u * ℓ) := by
    have h1 : HasDerivAt (fun t : ℝ => ℓ • z.1 + c + t • p) p (u * ℓ) := by
      simpa using ((hasDerivAt_id (u * ℓ)).smul_const p).const_add (ℓ • z.1 + c)
    exact (HasDerivAt.prodMk h1 (hasDerivAt_const (u * ℓ) (z.2 + p))).hasDerivWithinAt
  have halong := hasDerivWithinAt_along_of_space (E := fun t z => (z.2, V t z.1)) hu' hf2 hM1 hM2
    hcont heq hΓd
  have hsc : HasDerivWithinAt (fun u' : ℝ => u' * ℓ) ℓ (Icc (a / ℓ) (b / ℓ)) u := by
    simpa using (hasDerivAt_mul_const ℓ (x := u)).hasDerivWithinAt
  have hcomp := (halong.scomp u hsc hmaps).const_mul (ℓ ^ d)
  have hfun : (fun u' => frameScale ℓ c p f u' z) =
      fun u' => ℓ ^ d * ((fun t => f t (Γ t)) ∘ fun u' => u' * ℓ) u' := by
    funext u'
    simp only [frameScale, Function.comp, hΓ, smul_frame_eq hℓ]
  rw [hfun]
  convert hcomp using 1
  have hd : Differentiable ℝ (f (u * ℓ)) := (hf2 _ hu').differentiable (by norm_num)
  rw [(hasFDerivAt_frameScale hℓ c p u hd z).fderiv]
  simp only [hΓ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_frame_eq hℓ, smul_eq_mul]
  have e1 : ((p, 0) : Phase d) - (z.2 + p, V (u * ℓ) (ℓ • z.1 + c + (u * ℓ) • p)) =
      -((z.2, V (u * ℓ) (ℓ • z.1 + c + (u * ℓ) • p)) : Phase d) := by
    ext <;> simp
  have e2 : ((ℓ • z.2, ℓ • V (u * ℓ) (ℓ • z.1 + c + (u * ℓ) • p)) : Phase d) =
      ℓ • ((z.2, V (u * ℓ) (ℓ • z.1 + c + (u * ℓ) • p)) : Phase d) := rfl
  rw [e1, e2, map_neg, map_smul, smul_eq_mul]
  ring

end KineticRiesz.Impl.LaneH.G4b
