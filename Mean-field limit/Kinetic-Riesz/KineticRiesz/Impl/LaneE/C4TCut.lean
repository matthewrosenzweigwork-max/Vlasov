module

public import KineticRiesz.Impl.LaneE.C4Ang
public import KineticRiesz.Impl.LaneA.LemEstTangent

/-!
# th:main approximation chain, C4.2: the transverse cutoff `B(Z) = ∏_k ψ((|x^{(k)}|² + |v^{(k)}|²)/δ²)` (source l.5354-5358)

Smoothness, `0 ≤ B ≤ 1`, the omitted region `{1 - B ≠ 0} ⊆ ⋃_k {|x^{(k)}|, |v^{(k)}| ≤ 2δ}`, and the phase-gradient bound
`‖DB‖ ≤ K/δ` with `K` independent of `δ` ("its phase gradient is `O_T(1/δ)`", l.5366, before composition with the flow).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set Filter Topology
open KineticRiesz.Impl.LaneA.LemEst

variable {d q : ℕ}

/-- `|x^{(k)}|² + |v^{(k)}|²`. -/
noncomputable def planeSq (hq : 2 * q ≤ d) (k : Fin q) (z : Phase d) : ℝ :=
  ‖pvec hq k z.1‖ ^ 2 + ‖pvec hq k z.2‖ ^ 2

/-- One factor `ψ((|x^{(k)}|² + |v^{(k)}|²)/δ²)`. -/
noncomputable def tFac (hq : 2 * q ≤ d) (δ : ℝ) (k : Fin q) (z : Phase d) : ℝ :=
  psi (planeSq hq k z / δ ^ 2)

/-- The transverse cutoff `B(Z) = ∏_k ψ((|x^{(k)}|² + |v^{(k)}|²)/δ²)` (l.5355-5356). -/
noncomputable def transCut (q : ℕ) (hq : 2 * q ≤ d) (δ : ℝ) (z : Phase d) : ℝ :=
  ∏ k : Fin q, tFac hq δ k z

/-- Copy of `C4PlaneDist.pvec_sub` (same statement and proof; C4PlaneDist is not staged yet). -/
theorem pvec_sub' (hq : 2 * q ≤ d) (k : Fin q) (y y' : Pos d) :
    pvec hq k (y - y') = pvec hq k y - pvec hq k y' := by
  simp only [pvec, PiLp.sub_apply, sub_smul]
  abel

theorem contDiff_pvec_comp {f : Phase d → Pos d} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hq : 2 * q ≤ d) (k : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => pvec hq k (f z) := by
  have ha := (EuclideanSpace.proj (𝕜 := ℝ) (ixA hq k)).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) |>.comp hf
  have hb := (EuclideanSpace.proj (𝕜 := ℝ) (ixB hq k)).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) |>.comp hf
  exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

theorem contDiff_planeSq (hq : 2 * q ≤ d) (k : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (planeSq hq k) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_pvec_comp contDiff_fst hq k)).add
    ((contDiff_norm_sq ℝ).comp (contDiff_pvec_comp contDiff_snd hq k))

theorem contDiff_tFac (hq : 2 * q ≤ d) (δ : ℝ) (k : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tFac hq δ k) :=
  contDiff_psi.comp ((contDiff_planeSq hq k).div_const _)

theorem contDiff_transCut (hq : 2 * q ≤ d) (δ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (transCut q hq δ) := by
  unfold transCut
  exact contDiff_prod fun k _ => contDiff_tFac hq δ k

theorem transCut_nonneg (hq : 2 * q ≤ d) (δ : ℝ) (z : Phase d) : 0 ≤ transCut q hq δ z :=
  Finset.prod_nonneg fun _ _ => psi_nonneg _

theorem transCut_le_one (hq : 2 * q ≤ d) (δ : ℝ) (z : Phase d) : transCut q hq δ z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => psi_nonneg _) fun _ _ => psi_le_one _

/-- The omitted region: `1 - B(z) ≠ 0` forces both components in some plane to be `≤ 2δ`. -/
theorem exists_plane_small (hq : 2 * q ≤ d) {δ : ℝ} (hδ : 0 < δ) {z : Phase d}
    (hz : 1 - transCut q hq δ z ≠ 0) :
    ∃ k : Fin q, ‖pvec hq k z.1‖ ≤ 2 * δ ∧ ‖pvec hq k z.2‖ ≤ 2 * δ := by
  by_contra hne
  push Not at hne
  apply hz
  have h1 : ∀ k : Fin q, tFac hq δ k z = 1 := by
    intro k
    refine psi_eq_one ?_
    rw [le_div_iff₀ (by positivity), planeSq]
    by_cases h : ‖pvec hq k z.1‖ ≤ 2 * δ
    · have h2 := hne k h
      nlinarith [norm_nonneg (pvec hq k z.1)]
    · push Not at h
      nlinarith [norm_nonneg (pvec hq k z.2)]
  simp [transCut, h1]

/-- `h(r) = ψ(r²)` has bounded derivative. -/
theorem exists_lip_psiSq : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, |psi (a ^ 2) - psi (b ^ 2)| ≤ C * |a - b| := by
  set h : ℝ → ℝ := fun r => psi (r ^ 2) with hh
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := contDiff_psi.comp (contDiff_id.pow 2)
  have hcont : Continuous (deriv h) := hcd.continuous_deriv (by simp)
  have hcs : HasCompactSupport (deriv h) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr => ?_
    have hr4 : 4 < r ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr <;> nlinarith
    have hev : h =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {y : ℝ | 2 < y ^ 2} := isOpen_lt continuous_const (continuous_pow 2)
      filter_upwards [hopen.mem_nhds (show 2 < r ^ 2 by linarith)] with y hy
      exact psi_eq_one (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 0, le_max_right _ _, fun a b => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := h)
    (fun x _ => (hcd.differentiable (by simp) x)) (fun x _ => (hC x).trans (le_max_left C 0))
    (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs, hh] using this

/-- Euclidean length of `(x^{(k)}, v^{(k)})`. -/
noncomputable def planeR (hq : 2 * q ≤ d) (k : Fin q) (z : Phase d) : ℝ :=
  ‖(WithLp.toLp 2 (pvec hq k z.1, pvec hq k z.2) : WithLp 2 (Pos d × Pos d))‖

theorem planeR_sq (hq : 2 * q ≤ d) (k : Fin q) (z : Phase d) : planeR hq k z ^ 2 = planeSq hq k z := by
  rw [planeR, WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem norm_L2_le (a b : Pos d) :
    ‖(WithLp.toLp 2 (a, b) : WithLp 2 (Pos d × Pos d))‖ ≤ ‖a‖ + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  calc √(‖(WithLp.toLp 2 (a, b) : WithLp 2 (Pos d × Pos d)).fst‖ ^ 2 +
        ‖(WithLp.toLp 2 (a, b) : WithLp 2 (Pos d × Pos d)).snd‖ ^ 2)
      = √(‖a‖ ^ 2 + ‖b‖ ^ 2) := rfl
    _ ≤ √((‖a‖ + ‖b‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = ‖a‖ + ‖b‖ := Real.sqrt_sq (by positivity)

theorem planeR_lip (hq : 2 * q ≤ d) (k : Fin q) (z z' : Phase d) :
    |planeR hq k z - planeR hq k z'| ≤ 4 * ‖z - z'‖ := by
  have e : (WithLp.toLp 2 (pvec hq k z.1, pvec hq k z.2) : WithLp 2 (Pos d × Pos d)) -
      WithLp.toLp 2 (pvec hq k z'.1, pvec hq k z'.2) =
      WithLp.toLp 2 (pvec hq k (z - z').1, pvec hq k (z - z').2) := by
    rw [← WithLp.toLp_sub, Prod.fst_sub, Prod.snd_sub, pvec_sub', pvec_sub']; rfl
  have h1 := abs_norm_sub_norm_le
    (WithLp.toLp 2 (pvec hq k z.1, pvec hq k z.2) : WithLp 2 (Pos d × Pos d))
    (WithLp.toLp 2 (pvec hq k z'.1, pvec hq k z'.2))
  rw [e] at h1
  refine h1.trans ((norm_L2_le _ _).trans ?_)
  have h2 := (norm_pvec_le hq k (z - z').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (z - z')) zero_le_two)
  have h3 := (norm_pvec_le hq k (z - z').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (z - z')) zero_le_two)
  linarith

theorem tFac_eq (hq : 2 * q ≤ d) {δ : ℝ} (k : Fin q) (z : Phase d) :
    tFac hq δ k z = psi ((planeR hq k z / δ) ^ 2) := by
  rw [tFac, div_pow, planeR_sq]

/-- Phase gradient of the transverse cutoff: `‖DB‖ ≤ K/δ`, `K` independent of `δ` and `z`. -/
theorem exists_norm_fderiv_transCut_le (hq : 2 * q ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ z : Phase d, ‖fderiv ℝ (transCut q hq δ) z‖ ≤ K / δ := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_lip_psiSq
  refine ⟨q * (C * 4), mul_nonneg (Nat.cast_nonneg _) (by linarith), fun δ hδ z => ?_⟩
  have hfac : ∀ k : Fin q, ∀ z, ‖fderiv ℝ (tFac hq δ k) z‖ ≤ C * 4 / δ := by
    intro k z
    refine norm_fderiv_le_of_lip' ℝ (div_nonneg (by linarith) hδ.le) (Eventually.of_forall fun y => ?_)
    rw [tFac_eq, tFac_eq, Real.norm_eq_abs]
    refine (hC _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hδ]
    calc C * (|planeR hq k y - planeR hq k z| / δ) ≤ C * (4 * ‖y - z‖ / δ) := by
          gcongr; exact planeR_lip hq k y z
      _ = C * 4 / δ * ‖y - z‖ := by ring
  have hd : HasFDerivAt (transCut q hq δ)
      (∑ k ∈ Finset.univ, (∏ j ∈ Finset.univ.erase k, tFac hq δ j z) • fderiv ℝ (tFac hq δ k) z) z := by
    have := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun k => tFac hq δ k) (x := z)
      (fun k _ => ((contDiff_tFac hq δ k).differentiable (by simp) z).hasFDerivAt)
    exact this
  rw [hd.fderiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.univ, ‖(∏ j ∈ Finset.univ.erase k, tFac hq δ j z) • fderiv ℝ (tFac hq δ k) z‖
      ≤ ∑ _k ∈ (Finset.univ : Finset (Fin q)), C * 4 / δ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hp0 : 0 ≤ ∏ j ∈ Finset.univ.erase k, tFac hq δ j z := Finset.prod_nonneg fun _ _ => psi_nonneg _
        have hp1 : ∏ j ∈ Finset.univ.erase k, tFac hq δ j z ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => psi_nonneg _) fun _ _ => psi_le_one _
        rw [abs_of_nonneg hp0]
        calc (∏ j ∈ Finset.univ.erase k, tFac hq δ j z) * ‖fderiv ℝ (tFac hq δ k) z‖
            ≤ 1 * (C * 4 / δ) := mul_le_mul hp1 (hfac k z) (norm_nonneg _) zero_le_one
          _ = C * 4 / δ := one_mul _
    _ = q * (C * 4) / δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end KineticRiesz.Impl.LaneE.C4
