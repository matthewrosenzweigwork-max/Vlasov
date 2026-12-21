module

public import KineticRiesz.Impl.LaneH.MollKernel
public import KineticRiesz.Impl.LaneH.MollKernelShift
public import KineticRiesz.Impl.LaneH.MollKernelNorm

/-!
# lem:local, node N3d-c1 and N3d-c3: the mollified phase density (author H)

Interface Workers/H/shared/N3d_interface.lean.txt (v3), statements copied byte-for-byte.
Source l.9613-9633: `f^ε = χ_ε ⋆_x f`, its density is `χ_ε ⋆ ρ`, and it stays in the smooth,
rapidly decreasing class with bounds uniform in `ε`.

* `mollPhase_eq_sint`: `mollPhase χ f = sint χ inl f` (change of variables `x' = x - y`);
* `norm_pow_mul_sint_le`: the polynomial weight passes through a compactly supported shift;
* `mollPhase_decay` (c3) and `spatialDensity_mollPhase` (c1).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory Filter Topology Metric
open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- `mollPhase χ f (x, v) = ∫ y, χ y * f (x - y, v)`. -/
theorem mollPhase_eq_sint (χ : Pos d → ℝ) (f : Phase d → ℝ) :
    mollPhase χ f = sint χ (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) f := by
  funext z
  unfold mollPhase sint
  rw [← integral_sub_left_eq_self (fun x' => χ (z.1 - x') * f (x', z.2)) volume z.1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hz : z - (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) y = (z.1 - y, z.2) := by
    ext <;> simp
  simp only [hz, sub_sub_cancel, smul_eq_mul]

theorem norm_inl_le (y : Pos d) :
    ‖(ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) y‖ ≤ ‖y‖ := by
  simp [Prod.norm_def]

/-- The polynomial weight passes through a shift by a compactly supported weight. -/
theorem norm_pow_mul_sint_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : Pos d → ℝ} (hχi : Integrable χ) {R : ℝ}
    (hR : 0 ≤ R) (hχs : ∀ y, χ y ≠ 0 → ‖y‖ ≤ R) (J : Pos d →L[ℝ] E) (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    {U : E → F} {A0 AL : ℝ} (L : ℕ) (h0 : ∀ w, ‖U w‖ ≤ A0) (hL : ∀ w, ‖w‖ ^ L * ‖U w‖ ≤ AL)
    (z : E) :
    ‖z‖ ^ L * ‖sint χ J U z‖ ≤ (∫ y, ‖χ y‖) * ((1 + R) ^ L * 2 ^ L * (A0 + AL)) := by
  set K : ℝ := (1 + R) ^ L * 2 ^ L * (A0 + AL) with hK
  have hpt : ∀ y, ‖χ y‖ * (‖z‖ ^ L * ‖U (z - J y)‖) ≤ ‖χ y‖ * K := fun y => by
    by_cases hy : χ y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set w := z - J y
    have hyR := hχs y hy
    have hz : ‖z‖ ≤ ‖w‖ + R := by
      calc ‖z‖ = ‖w + J y‖ := by simp [w]
        _ ≤ ‖w‖ + ‖J y‖ := norm_add_le _ _
        _ ≤ ‖w‖ + R := by linarith [hJ y]
    have hw0 := norm_nonneg w
    have h1 : ‖z‖ ^ L ≤ (1 + R) ^ L * (2 ^ L * (1 + ‖w‖ ^ L)) := by
      calc ‖z‖ ^ L ≤ ((1 + R) * (1 + ‖w‖)) ^ L :=
            pow_le_pow_left₀ (norm_nonneg _) (by nlinarith) L
        _ = (1 + R) ^ L * (1 + ‖w‖) ^ L := mul_pow _ _ _
        _ ≤ (1 + R) ^ L * (2 ^ L * (1 + ‖w‖ ^ L)) :=
            mul_le_mul_of_nonneg_left (one_add_pow_le L hw0) (by positivity)
    have hU0 := norm_nonneg (U w)
    have hA := h0 w
    have hB := hL w
    calc ‖z‖ ^ L * ‖U w‖ ≤ (1 + R) ^ L * (2 ^ L * (1 + ‖w‖ ^ L)) * ‖U w‖ :=
          mul_le_mul_of_nonneg_right h1 hU0
      _ = (1 + R) ^ L * 2 ^ L * (‖U w‖ + ‖w‖ ^ L * ‖U w‖) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
  calc ‖z‖ ^ L * ‖sint χ J U z‖ ≤ ‖z‖ ^ L * ∫ y, ‖χ y‖ * ‖U (z - J y)‖ :=
        mul_le_mul_of_nonneg_left (norm_sint_le χ J U z) (by positivity)
    _ = ∫ y, ‖χ y‖ * (‖z‖ ^ L * ‖U (z - J y)‖) := by
        rw [← integral_const_mul]
        congr 1; funext y; ring
    _ ≤ ∫ y, ‖χ y‖ * K :=
        integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (hχi.norm.mul_const K)
          (ae_of_all _ hpt)
    _ = (∫ y, ‖χ y‖) * K := integral_mul_const K _

theorem bdd_of_decay {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} {f : ι → E → F}
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C) (i : ι) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k => by
  obtain ⟨C, hC⟩ := hdec k 0
  exact ⟨C, fun z => by simpa using hC i z⟩

/-- **N3d-c3.** `mollPhase` keeps smoothness and the frozen-style decay, uniformly in the family and in the
mollifier (`χ ≥ 0`, `∫ χ = 1`, support in the unit ball). -/
theorem mollPhase_decay {d : ℕ} {κ ι : Type} {χ : κ → Pos d → ℝ} (hχ0 : ∀ e x, 0 ≤ χ e x)
    (hχ1 : ∀ e, ∫ x, χ e x = 1) (hχs : ∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1)
    {f : ι → Phase d → ℝ} (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C) :
    (∀ e i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollPhase (χ e) (f i))) ∧
      ∀ k L : ℕ, ∃ C : ℝ, ∀ e i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (mollPhase (χ e) (f i)) z‖ ≤ C := by
  have hχi : ∀ e, Integrable (χ e) := fun e => integrable_of_integral_eq_one (hχ1 e)
  have hn1 : ∀ e, ∫ y, ‖χ e y‖ = 1 := fun e => by
    simp only [Real.norm_of_nonneg (hχ0 e _)]; exact hχ1 e
  have hsupp : ∀ e y, χ e y ≠ 0 → ‖y‖ ≤ 1 := fun e y hy => by
    have := hχs e (subset_tsupport _ hy)
    rwa [mem_closedBall_zero_iff] at this
  refine ⟨fun e i => ?_, fun k L => ?_⟩
  · rw [mollPhase_eq_sint]
    exact contDiff_sint (hχi e) _ (hf i) (bdd_of_decay hdec i)
  · obtain ⟨C0, hC0⟩ := hdec k 0
    obtain ⟨CL, hCL⟩ := hdec k L
    refine ⟨1 * ((1 + 1) ^ L * 2 ^ L * (C0 + CL)), fun e i z => ?_⟩
    rw [mollPhase_eq_sint, iteratedFDeriv_sint (hχi e) _ k (hf i) (bdd_of_decay hdec i)]
    have h := norm_pow_mul_sint_le (hχi e) zero_le_one (hsupp e) _ norm_inl_le L
      (fun w => by simpa using hC0 i w) (hCL i) z
    rw [hn1 e] at h
    exact h

theorem conv_eq_sint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : Pos d → ℝ)
    (G : Pos d → F) : conv χ G = sint χ (ContinuousLinearMap.id ℝ (Pos d)) G := rfl

/-- The density of `mollPhase χ f` is `χ ⋆ ρ_f` (Fubini). -/
theorem spatialDensity_mollPhase_eq {χ : Pos d → ℝ} (hχc : Continuous χ) (hχi : Integrable χ)
    {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    spatialDensity (mollPhase χ f) = conv χ (spatialDensity f) := by
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  obtain ⟨C, hC⟩ := (phaseDecay_of_decay (fun _ : Unit => hf) hdec' 0).bound
  funext x
  set Φ : Pos d × Pos d → ℝ := fun p => χ p.2 * f (x - p.2, p.1) with hΦ
  have hfc : Continuous f := hf.continuous
  have hmeas : AEStronglyMeasurable Φ ((volume : Measure (Pos d)).prod volume) :=
    (Continuous.mul (hχc.comp continuous_snd) (hfc.comp ((continuous_const.sub continuous_snd).prodMk
      continuous_fst))).aestronglyMeasurable
  have hdom : Integrable (fun p : Pos d × Pos d =>
      (C * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1))) * ‖χ p.2‖) ((volume : Measure (Pos d)).prod volume) :=
    (integrable_vweight.const_mul C).mul_prod hχi.norm
  have hΦi : Integrable Φ ((volume : Measure (Pos d)).prod volume) := by
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    have h1 := hC () (x - p.2, p.1)
    have hw1 := weight_le_one (d := d) (N := ((0 : ℕ) : ℝ)) (by simp) (x - p.2)
    have hw0 := weight_nonneg (d := d) ((0 : ℕ) : ℝ) (x - p.2)
    have hv0 := weight_nonneg (d := d) ((d : ℝ) + 1) p.1
    have hC0 : 0 ≤ C := by
      have h2 : 0 * ((1 + ‖x - p.2‖) ^ (-((0 : ℕ) : ℝ)) * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1))) ≤
          C * ((1 + ‖x - p.2‖) ^ (-((0 : ℕ) : ℝ)) * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1))) := by
        rw [zero_mul]; exact (norm_nonneg _).trans h1
      exact le_of_mul_le_mul_right h2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by positivity) _))
    simp only [hΦ, norm_mul]
    calc ‖χ p.2‖ * ‖f (x - p.2, p.1)‖
        ≤ ‖χ p.2‖ * (C * ((1 + ‖x - p.2‖) ^ (-((0 : ℕ) : ℝ)) * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖χ p.2‖ * (C * (1 * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1)))) := by gcongr
      _ = C * (1 + ‖p.1‖) ^ (-((d : ℝ) + 1)) * ‖χ p.2‖ := by ring
  have hsw := integral_integral_swap (f := fun v y => Φ (v, y)) hΦi
  have hL : spatialDensity (mollPhase χ f) x = ∫ v, ∫ y, Φ (v, y) := by
    unfold spatialDensity
    rw [mollPhase_eq_sint]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    unfold sint
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hz : (x, v) - (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) y = (x - y, v) := by
      ext <;> simp
    simp only [hz, hΦ, smul_eq_mul]
  have hR : conv χ (spatialDensity f) x = ∫ y, ∫ v, Φ (v, y) := by
    unfold conv spatialDensity
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hΦ, smul_eq_mul]
    rw [integral_const_mul]
  rw [hL, hR, hsw]

/-- **N3d-c1.** The spatial density of `mollPhase χ f` is `χ ⋆ ρ_f`, and so are its derivatives. -/
theorem spatialDensity_mollPhase {d : ℕ} {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {f : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    spatialDensity (mollPhase χ f) = conv χ (spatialDensity f) ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k (spatialDensity (mollPhase χ f)) =
        conv χ (iteratedFDeriv ℝ k (spatialDensity f)) := by
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have he := spatialDensity_mollPhase_eq hχ.continuous hχi hf hdec
  refine ⟨he, fun k => ?_⟩
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  have hρ := decayAll_spatialDensity (fun _ : Unit => hf) hdec' 0
  have hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (spatialDensity f) z‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hρ.2 k
    exact ⟨C, fun z => by simpa using hC () z⟩
  rw [he, conv_eq_sint, conv_eq_sint]
  exact iteratedFDeriv_sint hχi _ k (hρ.1 ()) hb

end KineticRiesz.Impl.LaneH.MollKernel
