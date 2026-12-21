module

public import KineticRiesz.Impl.LaneA.LemEstLipGap
public import KineticRiesz.Impl.LaneE.C4FlowLip

/-!
# lem:est LE-9b, part 2c (author A): generic C¹-gap estimates

Generic lemmas used at the `C¹` level of PRD-67's Lagrangian route (notes/LE9B_ROUTE.txt, UPDATE (15:00), 9b-2):
- `comp_gap_four`: the composition gap `(f p - f q) - (f p' - f q')`, bounded by the mixed difference
  `m = ‖(p - q) - (p' - q')‖` (four-point form of `LemEstLipGap.comp_gap_le`).
- `back_lip`: backward Gronwall for two trajectories of a `K`-Lipschitz field: `‖γ₁ 0 - γ₂ 0‖ ≤ ‖γ₁ t - γ₂ t‖ e^{Kt}`
  (co-Lipschitz bound of the reference flow `Φ_t`). Pattern and `traj_lip` from E's staged `LaneE.C4FlowLip`.
- `dens_gap_lip`: for `P = Ψ_{j,0,t}` with right inverse `Pinv = Ψ_{j,t,0}`, a reference map `Q = Φ_t` that is
  co-Lipschitz with constant `c`, and `f = f_t` with `‖Df‖ ≤ A₁`, `Lip Df ≤ A₂`: if the forward gap `P - Q` has
  Lipschitz quotient `≤ λ`, sup `≤ g`, and `c λ ≤ 1/2`, then `Pinv` is `2c`-Lipschitz (pointwise absorption), and
  the density gap `y ↦ f (Q (Pinv y)) - f y` (`= μ_{j,t} - f_t`) has Lipschitz quotient
  `≤ A₁ λ (2c) + A₂ g (1 + λ (2c))` and sup `≤ A₁ g`.
- `mixed_deriv_le`: the derivative of the mixed difference of the forward gap, bounded through the Lipschitz
  constant `κ` of the field gap and the `C^{1,1}` constants of the reference field.
Constants are the displayed ones only (PRD-67 P-2).
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneA.LemEstC1Gap

open KineticRiesz.Impl.LaneA.LemEstLipGap
open scoped NNReal

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean-value bound for a map with bounded derivative on the whole space. -/
theorem lip_of_deriv_bound {f : X → F} {Df : X → X →L[ℝ] F} (hf : ∀ x, HasFDerivAt f (Df x) x) {A₁ : ℝ}
    (hA₁ : ∀ x, ‖Df x‖ ≤ A₁) (y y' : X) : ‖f y - f y'‖ ≤ A₁ * ‖y - y'‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x _ => (hf x).hasFDerivWithinAt)
    (fun x _ => hA₁ x) (Set.mem_univ y') (Set.mem_univ y)

/-- **Composition gap at four points.** For `f` with `‖Df‖ ≤ A₁`, `Lip Df ≤ A₂`:
`‖(f p - f q) - (f p' - f q')‖ ≤ A₁ m + A₂ ‖p' - q'‖ (‖q - q'‖ + m)`, `m = ‖(p - q) - (p' - q')‖`. -/
theorem comp_gap_four {f : X → F} {Df : X → X →L[ℝ] F} (hf : ∀ x, HasFDerivAt f (Df x) x) {A₁ A₂ : ℝ}
    (hA₂0 : 0 ≤ A₂) (hA₁ : ∀ x, ‖Df x‖ ≤ A₁) (hA₂ : ∀ x x', ‖Df x - Df x'‖ ≤ A₂ * ‖x - x'‖)
    (p q p' q' : X) :
    ‖(f p - f q) - (f p' - f q')‖ ≤
      A₁ * ‖(p - q) - (p' - q')‖ + A₂ * ‖p' - q'‖ * (‖q - q'‖ + ‖(p - q) - (p' - q')‖) := by
  set e := p - q with he
  set e' := p' - q' with he'
  set ψ : ℝ → F := fun s => f (q + s • e) - f (q' + s • e') with hψ
  have hline : ∀ (a v : X) (s : ℝ), HasDerivAt (fun s : ℝ => a + s • v) v s := fun a v s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add a
  have hder : ∀ s : ℝ, HasDerivAt ψ (Df (q + s • e) e - Df (q' + s • e') e') s := fun s =>
    (HasFDerivAt.comp_hasDerivAt s (hf _) (hline q e s)).sub
      (HasFDerivAt.comp_hasDerivAt s (hf _) (hline q' e' s))
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖Df (q + s • e) e - Df (q' + s • e') e'‖ ≤
      A₁ * ‖e - e'‖ + A₂ * ‖e'‖ * (‖q - q'‖ + ‖e - e'‖) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2.le
    have hsplit : Df (q + s • e) e - Df (q' + s • e') e' =
        Df (q + s • e) (e - e') + (Df (q + s • e) - Df (q' + s • e')) e' := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have h1 : ‖Df (q + s • e) (e - e')‖ ≤ A₁ * ‖e - e'‖ :=
      ((Df _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA₁ _) (norm_nonneg _))
    have hpt : ‖(q + s • e) - (q' + s • e')‖ ≤ ‖q - q'‖ + ‖e - e'‖ := by
      have : (q + s • e) - (q' + s • e') = (q - q') + s • (e - e') := by
        simp only [smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1
    have h2 : ‖(Df (q + s • e) - Df (q' + s • e')) e'‖ ≤ A₂ * ‖e'‖ * (‖q - q'‖ + ‖e - e'‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have := (hA₂ (q + s • e) (q' + s • e')).trans (mul_le_mul_of_nonneg_left hpt hA₂0)
      have := mul_le_mul_of_nonneg_right this (norm_nonneg e')
      linarith
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hder s).hasDerivWithinAt) hbound
  have hψ1 : ψ 1 - ψ 0 = (f p - f q) - (f p' - f q') := by
    simp only [hψ, one_smul, zero_smul, add_zero, he, he', add_sub_cancel]
    abel
  rw [← hψ1]
  exact hmv

/-- **Backward Gronwall** for two trajectories of a `K`-Lipschitz field on `[0, t]`. -/
theorem back_lip {V : ℝ → X → X} {K : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (hV : ∀ u ∈ Icc 0 t, LipschitzWith K (V u))
    {γ₁ γ₂ : ℝ → X} (h₁ : ∀ u ∈ Icc 0 t, HasDerivWithinAt γ₁ (V u (γ₁ u)) (Icc 0 t) u)
    (h₂ : ∀ u ∈ Icc 0 t, HasDerivWithinAt γ₂ (V u (γ₂ u)) (Icc 0 t) u) :
    ‖γ₁ 0 - γ₂ 0‖ ≤ ‖γ₁ t - γ₂ t‖ * Real.exp (K * t) := by
  have hmap : MapsTo (fun σ : ℝ => t - σ) (Icc 0 t) (Icc 0 t) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hder : ∀ {γ : ℝ → X}, (∀ u ∈ Icc 0 t, HasDerivWithinAt γ (V u (γ u)) (Icc 0 t) u) →
      ∀ σ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun σ => γ (t - σ))
        ((fun σ (w : X) => -V (t - σ) w) σ (γ (t - σ))) (Icc 0 t) σ := fun hγ σ hσ => by
    have h1 := (hγ (t - σ) (hmap hσ)).scomp σ (((hasDerivAt_id σ).const_sub t).hasDerivWithinAt) hmap
    simpa [Function.comp_def] using h1
  have hV' : ∀ σ ∈ Icc (0 : ℝ) t, LipschitzWith K ((fun σ (w : X) => -V (t - σ) w) σ) :=
    fun σ hσ => LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_neg_neg]; exact (hV (t - σ) (hmap hσ)).dist_le_mul x y
  have h := LaneE.C4.traj_lip hV' (hder h₁) (hder h₂) ht
  simpa only [sub_self, sub_zero] using h

/-- **Density gap through the inverse comparison flow.** -/
theorem dens_gap_lip {f : X → F} {Df : X → X →L[ℝ] F} (hf : ∀ x, HasFDerivAt f (Df x) x) {A₁ A₂ : ℝ}
    (hA₂0 : 0 ≤ A₂) (hA₁ : ∀ x, ‖Df x‖ ≤ A₁) (hA₂ : ∀ x x', ‖Df x - Df x'‖ ≤ A₂ * ‖x - x'‖)
    {P Q Pinv : X → X} (hP : ∀ y, P (Pinv y) = y) {lam g c : ℝ} (hlam0 : 0 ≤ lam) (hc0 : 0 ≤ c)
    (hco : ∀ x x', ‖x - x'‖ ≤ c * ‖Q x - Q x'‖)
    (hlam : ∀ x x', ‖(P x - Q x) - (P x' - Q x')‖ ≤ lam * ‖x - x'‖) (hg : ∀ x, ‖P x - Q x‖ ≤ g)
    (hsmall : c * lam ≤ 1 / 2) (y y' : X) :
    ‖Pinv y - Pinv y'‖ ≤ 2 * c * ‖y - y'‖ ∧
    ‖(f (Q (Pinv y)) - f y) - (f (Q (Pinv y')) - f y')‖ ≤
      (A₁ * (lam * (2 * c)) + A₂ * g * (1 + lam * (2 * c))) * ‖y - y'‖ ∧
    ‖f (Q (Pinv y)) - f y‖ ≤ A₁ * g := by
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hfwd : ∀ x x', ‖(Q x - P x) - (Q x' - P x')‖ ≤ lam * ‖x - x'‖ := fun x x' => by
    have : (Q x - P x) - (Q x' - P x') = -((P x - Q x) - (P x' - Q x')) := by abel
    rw [this, norm_neg]; exact hlam _ _
  have hLip : ‖Pinv y - Pinv y'‖ ≤ 2 * c * ‖y - y'‖ := by
    set D := ‖Pinv y - Pinv y'‖ with hD
    have h1 := hco (Pinv y) (Pinv y')
    have h2 : ‖Q (Pinv y) - Q (Pinv y')‖ ≤ ‖y - y'‖ + lam * D := by
      have e : Q (Pinv y) - Q (Pinv y') = (P (Pinv y) - P (Pinv y')) +
          ((Q (Pinv y) - P (Pinv y)) - (Q (Pinv y') - P (Pinv y'))) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (le_of_eq (by rw [hP, hP])) (hfwd _ _))
    have h3 : D ≤ c * ‖y - y'‖ + c * lam * D := by
      have := mul_le_mul_of_nonneg_left h2 hc0
      rw [← hD] at h1
      nlinarith
    have hD0 : 0 ≤ D := norm_nonneg _
    have hy0 : 0 ≤ ‖y - y'‖ := norm_nonneg _
    nlinarith
  have hfy : ∀ z, f (P (Pinv z)) = f z := fun z => by rw [hP]
  have hid : ‖P (Pinv y) - P (Pinv y')‖ ≤ 1 * ‖y - y'‖ := by rw [hP, hP, one_mul]
  have hgap : ‖Q (Pinv y') - P (Pinv y')‖ ≤ g := by rw [norm_sub_rev]; exact hg _
  refine ⟨hLip, ?_, ?_⟩
  · have hlam' : ‖(Q (Pinv y) - P (Pinv y)) - (Q (Pinv y') - P (Pinv y'))‖ ≤
        (lam * (2 * c)) * ‖y - y'‖ := by
      refine (hfwd _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hLip]) hlam0
    have hc := comp_gap_le (P := fun z => Q (Pinv z)) (Q := fun z => P (Pinv z)) hf hA₂0 hA₁ hA₂
      (by positivity) zero_le_one y y' hlam' hgap hid
    beta_reduce at hc
    rw [hfy, hfy] at hc
    exact hc
  · have h := lip_of_deriv_bound hf hA₁ (Q (Pinv y)) (P (Pinv y))
    rw [hP] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hA₁0)
    have := hg (Pinv y)
    rwa [hP, norm_sub_rev] at this

/-- **Mixed-difference derivative.** With `D = V^Ψ - V^f` `κ`-Lipschitz and `V^f` with `‖DV^f‖ ≤ A₁`,
`Lip DV^f ≤ A₂`, the derivative of `(P w - Q w) - (P w' - Q w')` along the flows is bounded linearly in the
mixed difference `φ` itself. -/
theorem mixed_deriv_le {Vf VΨ : X → X} {DVf : X → X →L[ℝ] X} (hVf : ∀ x, HasFDerivAt Vf (DVf x) x)
    {A₁ A₂ κ : ℝ} (hA₂0 : 0 ≤ A₂) (hκ0 : 0 ≤ κ) (hA₁ : ∀ x, ‖DVf x‖ ≤ A₁)
    (hA₂ : ∀ x x', ‖DVf x - DVf x'‖ ≤ A₂ * ‖x - x'‖)
    (hκ : ∀ z z', ‖(VΨ z - Vf z) - (VΨ z' - Vf z')‖ ≤ κ * ‖z - z'‖)
    {p q p' q' : X} {g ℓ e : ℝ} (hg : ‖p' - q'‖ ≤ g) (hq : ‖q - q'‖ ≤ ℓ * e) :
    ‖(VΨ p - Vf q) - (VΨ p' - Vf q')‖ ≤
      (κ + A₁ + A₂ * g) * ‖(p - q) - (p' - q')‖ + (κ + A₂ * g) * ℓ * e := by
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  set m := ‖(p - q) - (p' - q')‖ with hm
  have e1 : (VΨ p - Vf q) - (VΨ p' - Vf q') =
      ((VΨ p - Vf p) - (VΨ p' - Vf p')) + ((Vf p - Vf q) - (Vf p' - Vf q')) := by abel
  rw [e1]
  have h1 : ‖(VΨ p - Vf p) - (VΨ p' - Vf p')‖ ≤ κ * (ℓ * e + m) := by
    refine (hκ p p').trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    have e2 : p - p' = (q - q') + ((p - q) - (p' - q')) := by abel
    rw [e2]
    exact (norm_add_le _ _).trans (add_le_add hq le_rfl)
  have h2 := comp_gap_four hVf hA₂0 hA₁ hA₂ p q p' q'
  rw [← hm] at h2
  have h3 : A₂ * ‖p' - q'‖ * (‖q - q'‖ + m) ≤ A₂ * g * (ℓ * e + m) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hg hA₂0) (add_le_add hq le_rfl) (by positivity) (by positivity)
  refine (norm_add_le _ _).trans ?_
  nlinarith

end KineticRiesz.Impl.LaneA.LemEstC1Gap
