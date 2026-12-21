module

public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Flow
public import KineticRiesz.Impl.LaneI.X7gIC3Lag
public import KineticRiesz.Impl.LaneI.X7gIC3Meas
public import KineticRiesz.Impl.LaneI.X7gIC3Slice
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase

/-!
# X7g IC.3b (source l.8935-8968): `Div A = 0` in the slab and the boundary form of `Div (1_(0,T) A)`

`slab_identity`: for a smooth solution with its characteristic flow on `[0,b]`, `0 < T ≤ b`, and any `C¹`
compactly supported space-time test field `Ψ`,
`∫₀ᵀ∫ ∑ᵢⱼ Aᵢⱼ ∂ⱼΨᵢ dx dt = [∫ ∑ᵢ A_{f_t}(0,i) Ψᵢ(t,x) dx]_{t=0}^{t=T}` with `A = A_{F_t} + diag(0, S_t)`.
The statements are the QB-approved text of `Workers/I/shared/X7gIC3_stmt_v1.txt` (sha256 13029b93...).
Route (Lagrangian): the slice at time `t` is `∫ f₀ DΘ(t,Φ_t)(1,V_t,E_t(X_t))` (`X7gIC3Slice.slice_core`, push-forward by the
flow `X7gIC3Flow.flow_facts`), whose time integral is a total derivative (`X7gIC3Lag.lag_ftc`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3Alg

theorem boundary_form {d : ℕ} {φ : Phase d → ℝ} (hφc : Continuous φ) {R : ℝ}
    (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) {Ψu : Pos d → Fin (d + 1) → ℝ}
    (hΨu : ∀ i, Continuous fun x => Ψu x i) :
    ∫ w, φ w * ∑ i, augVec w.2 i * Ψu w.1 i =
      ∫ x, ∑ i, phaseMat (fun v => φ (x, v)) 0 i * Ψu x i := by
  have hcs : HasCompactSupport φ := KineticRiesz.Impl.LaneI.X7gIC3Slice.compactSupport_of_vanish hR
  have hcont : Continuous fun w : Phase d => φ w * ∑ i, augVec w.2 i * Ψu w.1 i :=
    hφc.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_augVec i).comp continuous_snd).mul ((hΨu i).comp continuous_fst))
  have hint : Integrable (fun w : Pos d × Pos d => φ w * ∑ i, augVec w.2 i * Ψu w.1 i)
      (volume.prod volume) :=
    hcont.integrable_of_hasCompactSupport hcs.mul_right
  refine (integral_prod (fun w : Pos d × Pos d => φ w * ∑ i, augVec w.2 i * Ψu w.1 i) hint).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hi : ∀ i, Integrable fun v : Pos d => augVec v 0 * augVec v i * φ (x, v) := fun i =>
    integrable_aug_mul (hφc.comp (continuous_const.prodMk continuous_id))
      (KineticRiesz.Impl.LaneI.X7gIC3Slice.slice_vanish hR x) 0 i
  have e1 : ∀ i, phaseMat (fun v => φ (x, v)) 0 i * Ψu x i =
      ∫ v, augVec v 0 * augVec v i * φ (x, v) * Ψu x i := fun i => by
    rw [integral_mul_const]
    rfl
  simp_rw [e1]
  rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : augVec v 0 = 1 := by simp [augVec]
  rw [h0]
  ring

theorem field_slice_continuous {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    Continuous (rieszFieldSmooth s (f t)) := by
  have h := KineticRiesz.Impl.LaneI.X7gIC3Flow.continuous_ext_field hs hb hf
  have e : ((projIcc 0 b hb.le t : Icc (0 : ℝ) b) : ℝ) = t := by rw [projIcc_of_mem _ ht]
  have hm : Continuous fun x : Pos d => ((t : ℝ), x) := continuous_const.prodMk continuous_id
  have h2 := h.comp hm
  have h3 : (fun p : ℝ × Pos d => rieszFieldSmooth s
      (f ((projIcc 0 b hb.le p.1 : Icc (0 : ℝ) b) : ℝ)) p.2) ∘ (fun x : Pos d => ((t : ℝ), x)) =
      rieszFieldSmooth s (f t) := by
    funext x
    simp only [Function.comp_apply]
    rw [e]
  rw [h3] at h2
  exact h2

theorem slab_identity {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    rowDivPair (serreField s f T) Ψ =
      (∫ x, ∑ i, phaseMat (fun v => f T (x, v)) 0 i * Ψ (T, x) i) -
        ∫ x, ∑ i, phaseMat (fun v => f 0 (x, v)) 0 i * Ψ (0, x) i := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨R, C, hR0, hC0, hnn, hsupp, hbd, hpush⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC3Flow.flow_facts hs hf0 hc₀ hb hf hΦ
  have hfs : ∀ u ∈ Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f u) := fun u hu =>
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice hu hf'.smooth
  have hfc := KineticRiesz.Impl.LaneI.X7gIC3Flow.continuous_ext_f hb hf
  have hint := KineticRiesz.Impl.LaneI.X7gIC3Meas.slab_integrable hs0 hsd hb hTb hfc hfs hnn hsupp
    hbd hΨ hΨc
  have hΨcont : ∀ u i, Continuous fun x : Pos d => Ψ (u, x) i := fun u i =>
    (hΨ i).continuous.comp (continuous_const.prodMk continuous_id)
  -- the slice at time `t`
  have hslice : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫ x : Pos d, ∑ i, ∑ j, serreField s f T (t, x) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) =
        ∫ z, f₀ z * fderiv ℝ (theta Ψ) (t, Φ t z)
          (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) := fun t ht => by
    have htb : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.le.trans hTb⟩
    have hEc : Continuous (rieszFieldSmooth s (f t)) := field_slice_continuous hs hb hf htb
    obtain ⟨-, hsl⟩ := KineticRiesz.Impl.LaneI.X7gIC3Slice.slice_core hs0 hsd (hfs t htb)
      (hnn t htb) (hsupp t htb) (hbd t htb) hEc hΨ hΨc t
    have e : (fun x : Pos d => ∑ i, ∑ j, serreField s f T (t, x) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j)) =
        fun x => ∑ i, ∑ j, (phaseMat (fun v => f t (x, v)) +
          padSpatial (serreStress s (spatialDensity (f t)) x)) i j *
            fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := by
      funext x
      simp only [serreField, if_pos ht]
    rw [e, hsl]
    exact hpush t htb (fun w => fderiv ℝ (theta Ψ) (t, w) (1, (w.2, rieszFieldSmooth s (f t) w.1)))
  -- boundary values
  have hbdry : ∀ u ∈ Icc (0 : ℝ) b, ∫ z, f₀ z * theta Ψ (u, Φ u z) =
      ∫ x, ∑ i, phaseMat (fun v => f u (x, v)) 0 i * Ψ (u, x) i := fun u hu => by
    have h1 := hpush u hu (fun w => theta Ψ (u, w))
    have hfuc : Continuous (f u) := (hfs u hu).continuous
    rw [← h1]
    exact boundary_form (Ψu := fun x => Ψ (u, x)) hfuc (hsupp u hu) (hΨcont u)
  have hlag := KineticRiesz.Impl.LaneI.X7gIC3Lag.lag_ftc hs hb hf hΦ hc₀ (theta_contDiff hΨ)
    (show T ∈ Icc (0 : ℝ) b from ⟨hT0.le, hTb⟩)
  have hT : T ∈ Icc (0 : ℝ) b := ⟨hT0.le, hTb⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hzero : ∫ z, f₀ z * theta Ψ (0, z) = ∫ z, f₀ z * theta Ψ (0, Φ 0 z) := by
    simp only [hΦ'.1]
  have hg0 : ∀ t ∉ Ioo (0 : ℝ) T, ∀ x : Pos d, ∑ i, ∑ j, serreField s f T (t, x) i j *
      fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) = 0 := fun t ht x => by
    simp [serreField, ht]
  have hint' : Integrable (fun p : ℝ × Pos d => ∑ i, ∑ j, serreField s f T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j)) (volume.prod volume) := hint
  have hrow : rowDivPair (serreField s f T) Ψ = ∫ t in (0 : ℝ)..T, ∫ z, f₀ z *
      fderiv ℝ (theta Ψ) (t, Φ t z) (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) := by
    unfold rowDivPair
    calc ∫ p : ℝ × Pos d, ∑ i, ∑ j, serreField s f T p i j *
            fderiv ℝ (fun q => Ψ q i) p (dirST j)
        = ∫ t, ∫ x : Pos d, ∑ i, ∑ j, serreField s f T (t, x) i j *
            fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := integral_prod _ hint'
      _ = ∫ t in Ioo (0 : ℝ) T, ∫ x : Pos d, ∑ i, ∑ j, serreField s f T (t, x) i j *
            fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
          simp only [hg0 t ht, integral_zero]
      _ = ∫ t in Ioo (0 : ℝ) T, ∫ z, f₀ z * fderiv ℝ (theta Ψ) (t, Φ t z)
            (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => hslice t ht
      _ = ∫ t in Ioc (0 : ℝ) T, ∫ z, f₀ z * fderiv ℝ (theta Ψ) (t, Φ t z)
            (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) :=
          integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ t in (0 : ℝ)..T, ∫ z, f₀ z * fderiv ℝ (theta Ψ) (t, Φ t z)
            (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) :=
          (intervalIntegral.integral_of_le hT0.le).symm
  rw [hrow, ← hbdry T hT, ← hbdry 0 h0, ← hzero]
  have := hlag.1
  linarith

theorem slab_div_free {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i))
    (hΨs : ∀ i, tsupport (fun p => Ψ p i) ⊆ Set.Ioo 0 T ×ˢ Set.univ) :
    rowDivPair (serreField s f T) Ψ = 0 := by
  rw [slab_identity hs0 hsd hf0 hc₀ hb hf hΦ hT0 hTb hΨ hΨc]
  have hT : ∀ i x, Ψ (T, x) i = 0 := fun i x =>
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p i) (x := (T, x)) fun h => by
      have := (hΨs i h).1
      exact lt_irrefl T this.2
  have h0 : ∀ i x, Ψ (0, x) i = 0 := fun i x =>
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p i) (x := (0, x)) fun h => by
      have := (hΨs i h).1
      exact lt_irrefl (0 : ℝ) this.1
  simp [hT, h0]

end KineticRiesz.Impl.LaneI.X7gIC3
