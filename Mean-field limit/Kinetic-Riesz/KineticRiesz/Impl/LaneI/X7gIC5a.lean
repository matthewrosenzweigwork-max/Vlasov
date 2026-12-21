module

public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import KineticRiesz.Impl.LaneI.X7gIC5Meas
public import KineticRiesz.Impl.LaneI.X7gIC5Lag
public import KineticRiesz.Impl.LaneI.X7gIC5Push
public import KineticRiesz.Impl.LaneI.X7gIC5Int
public import KineticRiesz.Impl.LaneI.X7gIC5M
public import KineticRiesz.Impl.LaneI.X7gIC5Slice
public import KineticRiesz.Impl.LaneI.X7gIC3b
public import KineticRiesz.Impl.LaneI.X7gIC3Flow
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# X7g IC.5a (`Workers/I/shared/X7gIC5_stmt_v2.txt`): the label-restricted Galilean slab identity

For a smooth solution with its characteristic flow `Phi` and inverse `Yi` on `[0,b]`, a measurable label set `H`, a velocity shift `nu`,
the label density `h_t(w) = (1_H f_0)(Yi_t(w + (t nu, nu)))` and the matrix field `A_h = int (1,u)^{x2} h_t du` on the slab `0 < t < T`:
`int int sum_ij A_ij d_j Psi_i = [boundary]_0^T - int int m_t E_t(x + t nu) . Psi_{.+1}`, and `Div A_h = (0, m E_t(x + t nu))` in the open slab.
Route (Lagrangian): the slice at time `t` is `int (1_H f_0) D Theta_nu(t, Phi_t)(1, V_t, E_t(X_t))` (`X7gIC5Slice.slice_eq`),
whose time integral is a total derivative (`X7gIC5Lag.lag_ftc_w`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5a

open MeasureTheory Set KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC5 KineticRiesz.Impl.LaneI.X7gIC5Slice

theorem label_slab_identity {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Set.Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d)
    {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    rowDivPair (labelField H f₀ Yi ν T) Ψ =
      (∫ x, ∑ i, phaseMat (fun u => labelDensity H f₀ Yi ν T (x, u)) 0 i * Ψ (T, x) i) -
      (∫ x, ∑ i, phaseMat (fun u => labelDensity H f₀ Yi ν 0 (x, u)) 0 i * Ψ (0, x) i) -
      ∫ p in Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Pos d)),
        ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
          rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨Yc, R, C, hYcc, hYYc, hR0, hC0, hRC⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC5Push.label_data hs hf0 hc₀ hb hf hΦ hYi
  have hlb := KineticRiesz.Impl.LaneI.X7gIC5M.label_bounds hf0 H ν hRC
  have hRlab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 →
      ‖w‖ ≤ R + b * ‖ν‖ + ‖ν‖ := fun t ht => (hlb t ht).1
  have hClab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C := fun t ht =>
    (hlb t ht).2
  have hR0' : 0 ≤ R + b * ‖ν‖ + ‖ν‖ := by positivity
  have hmem : ∀ t ∈ Ioo (0 : ℝ) T, t ∈ Icc (0 : ℝ) b := fun t ht => ⟨ht.1.le, ht.2.le.trans hTb⟩
  have hT : T ∈ Icc (0 : ℝ) b := ⟨hT0.le, hTb⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hmlab : ∀ t ∈ Icc (0 : ℝ) b, Measurable (labelDensity H f₀ Yi ν t) := fun t ht => by
    rw [KineticRiesz.Impl.LaneI.X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc t ht)]
    exact (KineticRiesz.Impl.LaneI.X7gIC5Int.measurable_hl hf0c hH ν hYcc).comp
      (measurable_const.prodMk measurable_id)
  have hA := KineticRiesz.Impl.LaneI.X7gIC5Int.A_integrable hf0c hH ν hTb hYcc hYYc hR0' hC0 hRlab
    hClab hΨ hΨc
  have hA' : Integrable (fun p : ℝ × Pos d => ∑ i, ∑ j, labelField H f₀ Yi ν T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j)) (volume.prod volume) := hA
  have hM := KineticRiesz.Impl.LaneI.X7gIC5M.M_integrable (s := s) (f := f) hf0c hH ν hTb hYcc hYYc
    hR0' hC0 hRlab hClab
    (E := fun t x => rieszFieldSmooth s (f (projIcc 0 b hb.le t : ℝ)) x)
    (KineticRiesz.Impl.LaneI.X7gIC3Flow.continuous_ext_field hs hb hf)
    (fun t ht => by
      have e : ((projIcc 0 b hb.le t : Icc (0 : ℝ) b) : ℝ) = t := by rw [projIcc_of_mem _ ht]
      simp only [e])
    hΨ hΨc
  have hM' : Integrable ((Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator fun p : ℝ × Pos d =>
      ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
        rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ) (volume.prod volume) := hM
  -- Lagrangian total derivative
  have hg_m : Measurable (H.indicator f₀) := hf0c.measurable.indicator hH
  have hg_b : ∀ z, ‖H.indicator f₀ z‖ ≤ ‖f₀ z‖ := fun z => by
    by_cases hz : z ∈ H
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _
  have hlag := KineticRiesz.Impl.LaneI.X7gIC5Lag.lag_ftc_w hs hb hf hΦ hc₀ hg_m hg_b
    (thetaG_contDiff ν hΨ) hT
  have hbdry : ∀ t ∈ Icc (0 : ℝ) b, ∫ z, H.indicator f₀ z * thetaG ν Ψ (t, Φ t z) =
      ∫ x, ∑ i, phaseMat (fun u => labelDensity H f₀ Yi ν t (x, u)) 0 i * Ψ (t, x) i :=
    fun t ht => by
    have h1 := KineticRiesz.Impl.LaneI.X7gIC5Push.label_integral hs hb hf hΦ hYi H ν ht
      (fun w => theta Ψ (t, w))
    have h2 := KineticRiesz.Impl.LaneI.X7gIC5Meas.boundary_meas (hmlab t ht) (hRlab t ht)
      (hClab t ht) (Ψu := fun x => Ψ (t, x))
      (fun i => (hΨ i).continuous.comp (continuous_const.prodMk continuous_id))
    exact h1.symm.trans h2
  have hzero : ∫ z, H.indicator f₀ z * thetaG ν Ψ (0, z) =
      ∫ z, H.indicator f₀ z * thetaG ν Ψ (0, Φ 0 z) := by
    simp only [hΦ'.1]
  have hLagInt : IntegrableOn (fun t => ∫ z, H.indicator f₀ z * fderiv ℝ (thetaG ν Ψ) (t, Φ t z)
      (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1))) (Ioo (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0.le).1 hlag.2
  have hLag : ∫ t in Ioo (0 : ℝ) T, ∫ z, H.indicator f₀ z * fderiv ℝ (thetaG ν Ψ) (t, Φ t z)
      (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1)) =
      (∫ x, ∑ i, phaseMat (fun u => labelDensity H f₀ Yi ν T (x, u)) 0 i * Ψ (T, x) i) -
      (∫ x, ∑ i, phaseMat (fun u => labelDensity H f₀ Yi ν 0 (x, u)) 0 i * Ψ (0, x) i) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT0.le]
    have := hlag.1
    rw [hbdry T hT, hzero, hbdry 0 h0] at this
    linarith
  -- the slice at time `t`
  have hslice : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫ x : Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) =
        (∫ z, H.indicator f₀ z * fderiv ℝ (thetaG ν Ψ) (t, Φ t z)
          (1, ((Φ t z).2, rieszFieldSmooth s (f t) (Φ t z).1))) -
        ∫ x : Pos d, spatialDensity (labelDensity H f₀ Yi ν t) x *
          ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ := fun t ht => by
    have htb := hmem t ht
    have key := slice_eq hs hf0 hc₀ hb hf hΦ hYi hH ν htb (hmlab t htb) (hRlab t htb)
      (hClab t htb) hΨ
    have e : (fun x : Pos d => ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j)) =
        fun x => ∑ i, ∑ j, phaseMat (fun v => labelDensity H f₀ Yi ν t (x, v)) i j *
          fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := by
      funext x
      simp only [labelField, if_pos ht]
    rw [e]
    linarith
  have hg0 : ∀ t ∉ Ioo (0 : ℝ) T, ∀ x : Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
      fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) = 0 := fun t ht x => by
    simp [labelField, ht]
  have hrow : rowDivPair (labelField H f₀ Yi ν T) Ψ =
      ∫ t in Ioo (0 : ℝ) T, ∫ x : Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
        fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := by
    unfold rowDivPair
    calc ∫ p : ℝ × Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T p i j *
            fderiv ℝ (fun q => Ψ q i) p (dirST j)
        = ∫ t, ∫ x : Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
            fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := integral_prod _ hA'
      _ = ∫ t in Ioo (0 : ℝ) T, ∫ x : Pos d, ∑ i, ∑ j, labelField H f₀ Yi ν T (t, x) i j *
            fderiv ℝ (fun q => Ψ q i) (t, x) (dirST j) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
          simp only [hg0 t ht, integral_zero]
  -- the force term, Fubini on the slab
  have hMt : ∀ t : ℝ, ∫ x : Pos d, (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator
      (fun p : ℝ × Pos d => ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
        rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ) (t, x) =
      (Ioo (0 : ℝ) T).indicator (fun t => ∫ x : Pos d, spatialDensity (labelDensity H f₀ Yi ν t) x *
        ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ) t := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [indicator_of_mem (show (t, x) ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)) from
        ⟨ht, mem_univ x⟩)]
      simp only [Finset.mul_sum, mul_assoc]
    · rw [indicator_of_notMem ht]
      have hz : ∀ x : Pos d, (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator
          (fun p : ℝ × Pos d => ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
            rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ) (t, x) = 0 := fun x =>
        indicator_of_notMem (fun h => ht h.1) _
      simp only [hz, integral_zero]
  have hMIO : IntegrableOn (fun t => ∫ x : Pos d, spatialDensity (labelDensity H f₀ Yi ν t) x *
        ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ) (Ioo (0 : ℝ) T) := by
    rw [← integrable_indicator_iff measurableSet_Ioo]
    exact hM'.integral_prod_left.congr (Filter.Eventually.of_forall hMt)
  have hMint : ∫ p in Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)), ∑ k, spatialDensity
        (labelDensity H f₀ Yi ν p.1) p.2 * rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k *
          Ψ p k.succ =
      ∫ t in Ioo (0 : ℝ) T, ∫ x : Pos d, spatialDensity (labelDensity H f₀ Yi ν t) x *
        ∑ k, rieszFieldSmooth s (f t) (x + t • ν) k * Ψ (t, x) k.succ := by
    rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine (integral_prod _ hM').trans ?_
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall hMt)
  rw [hrow, setIntegral_congr_fun measurableSet_Ioo hslice, integral_sub hLagInt hMIO, hLag, hMint]

theorem label_div {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Set.Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d)
    {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i))
    (hΨs : ∀ i, tsupport (fun p => Ψ p i) ⊆ Set.Ioo 0 T ×ˢ Set.univ) :
    rowDivPair (labelField H f₀ Yi ν T) Ψ =
      - ∫ p in Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Pos d)),
        ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
          rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ := by
  rw [label_slab_identity hs0 hsd hf0 hc₀ hb hf hΦ hYi hH ν hT0 hTb hΨ hΨc]
  have hT : ∀ i x, Ψ (T, x) i = 0 := fun i x =>
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p i) (x := (T, x)) fun h => by
      have := (hΨs i h).1
      exact lt_irrefl T this.2
  have h0 : ∀ i x, Ψ (0, x) i = 0 := fun i x =>
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p i) (x := (0, x)) fun h => by
      have := (hΨs i h).1
      exact lt_irrefl (0 : ℝ) this.1
  simp only [hT, h0, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero, zero_sub]

end KineticRiesz.Impl.LaneI.X7gIC5a
