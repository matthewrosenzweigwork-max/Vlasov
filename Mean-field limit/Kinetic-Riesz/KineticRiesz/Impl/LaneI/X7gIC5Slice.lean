module

public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import KineticRiesz.Impl.LaneI.X7gIC5Meas
public import KineticRiesz.Impl.LaneI.X7gIC5Push
public import KineticRiesz.Impl.LaneI.X7gIC3b
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Slice
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneD.SpatialDecay

/-!
# X7g IC.5a, the slice identity in the Galilean frame

With `Θ_ν(t, w) = theta Ψ (t, w - (tν, ν))` the Lagrangian derivative along the flow splits as
`∫ (1_H f₀) DΘ_ν(t, Φ_t)(1, V_t, E_t(X_t)) = ∫ Σᵢⱼ A_ij D_jΨ_i dx + ∫ m_t(x) E_t(x + tν)·Ψ_{·+1}(t,x) dx`
for the label density `h_t`, `A = A_{h_t}`, `m_t = ∫ h_t dv`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5Slice

open Set MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC3Slice KineticRiesz.Impl.LaneI.X7gIC5

variable {d : ℕ}

/-- The test function in the Galilean frame: `Θ_ν(t, w) = theta Ψ (t, w - (tν, ν))`. -/
noncomputable def thetaG (ν : Pos d) (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) : ℝ × Phase d → ℝ :=
  fun p => theta Ψ (p.1, (p.2.1 - p.1 • ν, p.2.2 - ν))

theorem thetaG_contDiff (ν : Pos d) {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) : ContDiff ℝ 1 (thetaG ν Ψ) := by
  unfold thetaG
  exact (theta_contDiff hΨ).comp (contDiff_fst.prodMk
    (((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.smul contDiff_const)).prodMk
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const)))

theorem fderiv_thetaG (ν : Pos d) {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (u : ℝ) (w : Phase d) (e : Pos d) :
    fderiv ℝ (thetaG ν Ψ) (u, w) (1, (w.2, e)) =
      ∑ i, augVec (w.2 - ν) i * fderiv ℝ (fun q => Ψ q i) (u, w.1 - u • ν) (1, w.2 - ν) +
        ∑ k, e k * Ψ (u, w.1 - u • ν) k.succ := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × Phase d, ∀ r, γ r = (u + r, (w.1 + r • w.2, w.2 + r • e)) :=
    ⟨_, fun _ => rfl⟩
  have hγ0 : γ 0 = (u, w) := by simp [hγ]
  have hγd : HasDerivAt γ ((1 : ℝ), (w.2, e)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => u + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add u
    have h2 : HasDerivAt (fun r : ℝ => w.1 + r • w.2) w.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w.2).const_add w.1
    have h3 : HasDerivAt (fun r : ℝ => w.2 + r • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add w.2
    have := h1.prodMk (h2.prodMk h3)
    have hfun : γ = fun r => (u + r, (w.1 + r • w.2, w.2 + r • e)) := funext hγ
    rw [hfun]
    exact this
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ → ℝ × Phase d, ∀ r,
      γ' r = (u + r, ((w.1 - u • ν) + r • (w.2 - ν), (w.2 - ν) + r • e)) := ⟨_, fun _ => rfl⟩
  have hγ'0 : γ' 0 = (u, (w.1 - u • ν, w.2 - ν)) := by simp [hγ']
  have hγ'd : HasDerivAt γ' ((1 : ℝ), (w.2 - ν, e)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => u + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add u
    have h2 : HasDerivAt (fun r : ℝ => (w.1 - u • ν) + r • (w.2 - ν)) (w.2 - ν) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (w.2 - ν)).const_add (w.1 - u • ν)
    have h3 : HasDerivAt (fun r : ℝ => (w.2 - ν) + r • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (w.2 - ν)
    have := h1.prodMk (h2.prodMk h3)
    have hfun : γ' = fun r => (u + r, ((w.1 - u • ν) + r • (w.2 - ν), (w.2 - ν) + r • e)) :=
      funext hγ'
    rw [hfun]
    exact this
  have hcomp : thetaG ν Ψ ∘ γ = theta Ψ ∘ γ' := by
    funext r
    simp only [Function.comp, thetaG, hγ, hγ']
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show w.1 + r • w.2 - (u + r) • ν = w.1 - u • ν + r • (w.2 - ν)
      rw [add_smul, smul_sub]
      abel
    · show w.2 + r • e - ν = w.2 - ν + r • e
      abel
  have h1 : HasDerivAt (thetaG ν Ψ ∘ γ) (fderiv ℝ (thetaG ν Ψ) (γ 0) (1, (w.2, e))) 0 :=
    (((thetaG_contDiff ν hΨ).differentiable one_ne_zero (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγd
  have h2 : HasDerivAt (theta Ψ ∘ γ')
      (fderiv ℝ (theta Ψ) (γ' 0) (1, (w.2 - ν, e))) 0 :=
    (((theta_contDiff hΨ).differentiable one_ne_zero (γ' 0)).hasFDerivAt).comp_hasDerivAt 0 hγ'd
  rw [hγ0] at h1
  rw [hγ'0, ← hcomp] at h2
  exact (h1.unique h2).trans (fderiv_theta hΨ u (w.1 - u • ν) (w.2 - ν) e)

theorem integrable_ind_mul {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) (hf0c : Continuous f₀)
    (hc₀ : HasCompactSupport f₀) {H : Set (Phase d)} (hH : MeasurableSet H) {F : Phase d → ℝ}
    (hF : Continuous F) : Integrable (fun z => H.indicator f₀ z * F z) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hc₀.isCompact.isBounded
  obtain ⟨C₀, hC₀⟩ := hf0c.bounded_above_of_compact_support hc₀
  refine KineticRiesz.Impl.LaneI.X7gIC5Meas.integrable_mul_cont (hf0c.measurable.indicator hH)
    (R := R₀) (C := C₀) ?_ ?_ hF
  · intro z hz
    refine hR₀ z (subset_tsupport _ ?_)
    by_cases hzH : z ∈ H
    · rw [indicator_of_mem hzH] at hz
      exact hz
    · rw [indicator_of_notMem hzH] at hz
      exact absurd rfl hz
  · intro z
    by_cases hzH : z ∈ H
    · rw [indicator_of_mem hzH, ← Real.norm_eq_abs]
      exact hC₀ z
    · rw [indicator_of_notMem hzH, abs_zero]
      exact (norm_nonneg _).trans (hC₀ z)

theorem slice_eq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    {R C : ℝ} (hm : Measurable (labelDensity H f₀ Yi ν t))
    (hR : ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C) {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) :
    ∫ z, H.indicator f₀ z * fderiv ℝ (thetaG ν Ψ) (t, Φ t z)
        (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) =
      (∫ x : Pos d, ∑ i, ∑ j, phaseMat (fun v => labelDensity H f₀ Yi ν t (x, v)) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j)) +
        ∫ x : Pos d, spatialDensity (labelDensity H f₀ Yi ν t) x *
          ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hf0c : Continuous f₀ := by
    have h0 := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hEc : Continuous (rieszFieldSmooth s (f t)) :=
    KineticRiesz.Impl.LaneI.X7gIC3.field_slice_continuous hs hb hf ht
  have hΦc : Continuous (Φ t) := KineticRiesz.Impl.LaneI.X7gIC5Push.continuous_flow hs hb hf hΦ ht
  have hΛc : Continuous (lam Ψ t) := by
    unfold lam
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_augVec i).comp continuous_snd).mul
      ((((hΨ i).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_fst)).clm_apply
        (continuous_const.prodMk continuous_snd))
  have hΨcont : ∀ k : Fin d, Continuous fun x : Pos d => Ψ (t, x) k.succ := fun k =>
    (hΨ k.succ).continuous.comp (continuous_const.prodMk continuous_id)
  have hFt : Continuous fun x : Pos d =>
      ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ :=
    continuous_finsetSum _ fun k _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        (hEc.comp (continuous_id.add continuous_const))).mul (hΨcont k))
  have hshift : Continuous fun z : Phase d => Φ t z - (t • ν, ν) := hΦc.sub continuous_const
  have hlamc : Continuous fun z : Phase d => lam Ψ t (Φ t z - (t • ν, ν)) := hΛc.comp hshift
  have hFmc : Continuous fun z : Phase d => ∑ k, rieszFieldSmooth s (f t) (Φ t z).1 k *
      Ψ (t, (Φ t z).1 - t • ν) k.succ :=
    continuous_finsetSum _ fun k _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hEc.comp (continuous_fst.comp hΦc))).mul
        ((hΨ k.succ).continuous.comp
          (continuous_const.prodMk ((continuous_fst.comp hΦc).sub continuous_const))))
  have hΘ : ∀ z : Phase d, fderiv ℝ (thetaG ν Ψ) (t, Φ t z)
        (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) =
      lam Ψ t (Φ t z - (t • ν, ν)) + ∑ k, rieszFieldSmooth s (f t) (Φ t z).1 k *
        Ψ (t, (Φ t z).1 - t • ν) k.succ := fun z => by
    rw [fderiv_thetaG ν hΨ t (Φ t z) (rieszFieldSmooth s (f t) (Φ t z).1)]
    rfl
  simp_rw [hΘ, mul_add]
  rw [integral_add (integrable_ind_mul hf0 hf0c hc₀ hH hlamc) (integrable_ind_mul hf0 hf0c hc₀ hH hFmc)]
  congr 1
  · rw [← KineticRiesz.Impl.LaneI.X7gIC5Push.label_integral hs hb hf hΦ hYi H ν ht (lam Ψ t),
      ← (KineticRiesz.Impl.LaneI.X7gIC5Meas.slice_label hm hR hC hΨ t).2]
  · rw [KineticRiesz.Impl.LaneI.X7gIC5Meas.density_int hm hR hC hFt,
      KineticRiesz.Impl.LaneI.X7gIC5Push.label_integral hs hb hf hΦ hYi H ν ht
        (fun w => ∑ k, rieszFieldSmooth s (f t) (w.1 + t • ν) k * Ψ (t, w.1) k.succ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show H.indicator f₀ z * ∑ k, rieszFieldSmooth s (f t) (Φ t z).1 k *
        Ψ (t, (Φ t z).1 - t • ν) k.succ =
      H.indicator f₀ z * ∑ k, rieszFieldSmooth s (f t) ((Φ t z).1 - t • ν + t • ν) k *
        Ψ (t, (Φ t z).1 - t • ν) k.succ
    simp only [sub_add_cancel]

end KineticRiesz.Impl.LaneI.X7gIC5Slice
