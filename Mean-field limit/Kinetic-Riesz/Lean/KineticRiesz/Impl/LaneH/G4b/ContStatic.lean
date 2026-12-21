module

public import KineticRiesz.Impl.LaneH.G4b.FrameComp
public import KineticRiesz.Impl.LaneD.FieldQuant
public import KineticRiesz.Impl.LaneD.L4Mol

/-! # Lane H checked helper: lem:gavg node G4b-5(b), static part (bounds for the continuation criterion)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: `ContBounds` (G4b-5(b)), which feeds lem_local (5)
(`hloc5`: support radius `R` and `‖D^j F[f_t]‖ ≤ B`, `j ≤ 6`) for the total solution (l.7736-7766).
Provenance: the field bound is lane D's staged `KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le` (lem:local L2), the
density derivative formula is lane D's staged `KineticRiesz.Impl.LaneD.L4Mol.iteratedFDeriv_spatialDensity_apply`; both are used as is.
* `norm_iteratedFDeriv_spatialDensity_le_of_supp`: support in `closedBall 0 R` and `‖D^m φ‖ ≤ M` give the weighted
  bound `‖D^m ρ_φ y‖ ≤ M |B_R| (1+R)^{d+2} (1+‖y‖)^{-(d+2)}`.
* `field_bound_of_supp`: with D's FieldQuant, `‖D^j F[φ]‖ ≤ K M |B_R| (1+R)^{d+2}` for `j ≤ 6` from `C^7` bounds.
* `eq_frame`: `φ t z = ℓ^{-d} frameScale ℓ c p φ (t/ℓ) (frameLm ℓ⁻¹ z + sh)` (the frame of a component).
* `norm_iteratedFDeriv_frameSum_le`, `bounds_of_frame`: a normalized sum of frame profiles with `C^7` bounds and
  bounded supports has bounded support and a bounded field (`C^6`), with constants independent of the time. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz

variable {d : ℕ}

theorem iteratedFDeriv_eq_zero_of_norm_gt {φ : Phase d → ℝ} {R : ℝ}
    (hsupp : tsupport φ ⊆ closedBall 0 R) (m : ℕ) {w : Phase d} (hw : R < ‖w‖) :
    iteratedFDeriv ℝ m φ w = 0 := by
  by_contra h
  have h1 := hsupp (support_iteratedFDeriv_subset m h)
  rw [mem_closedBall, dist_zero_right] at h1
  linarith

/-- Weighted density derivative bound from a support radius and a sup bound. -/
theorem norm_iteratedFDeriv_spatialDensity_le_of_supp {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) {R M : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport φ ⊆ closedBall 0 R) (m : ℕ) (hM : ∀ z, ‖iteratedFDeriv ℝ m φ z‖ ≤ M) (y : Pos d) :
    ‖iteratedFDeriv ℝ m (spatialDensity φ) y‖ ≤
      M * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) *
        (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hV0 : 0 ≤ volume.real (closedBall (0 : Pos d) R) := measureReal_nonneg
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hw0 : 0 ≤ (1 + R) ^ ((d : ℝ) + 2) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by positivity
  rcases le_or_gt ‖y‖ R with hyR | hyR
  · -- inside: sup bound times the volume of the velocity ball
    have hbound : ‖iteratedFDeriv ℝ m (spatialDensity φ) y‖ ≤ M * volume.real (closedBall (0 : Pos d) R) := by
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hM0 hV0) fun e => ?_
      rw [KineticRiesz.Impl.LaneD.L4Mol.iteratedFDeriv_spatialDensity_apply hφ hdec m y e]
      have hg : Integrable ((closedBall (0 : Pos d) R).indicator fun _ => M * ∏ j, ‖e j‖) := by
        refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
        exact integrableOn_const measure_closedBall_lt_top.ne
      have hpt : ∀ v : Pos d, ‖iteratedFDeriv ℝ m φ (y, v)
          (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e j))‖ ≤
          (closedBall (0 : Pos d) R).indicator (fun _ => M * ∏ j, ‖e j‖) v := by
        intro v
        by_cases hv : v ∈ closedBall (0 : Pos d) R
        · rw [indicator_of_mem hv]
          refine ((iteratedFDeriv ℝ m φ (y, v)).le_opNorm _).trans ?_
          have hprod : ∏ j, ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e j)‖ = ∏ j, ‖e j‖ := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [ContinuousLinearMap.inl_apply]
          rw [hprod]
          exact mul_le_mul_of_nonneg_right (hM _) (Finset.prod_nonneg fun j _ => norm_nonneg _)
        · rw [indicator_of_notMem hv]
          have hvR : R < ‖v‖ := by
            rw [mem_closedBall, dist_zero_right, not_le] at hv; exact hv
          have hgt : R < ‖((y, v) : Phase d)‖ := hvR.trans_le (by
            rw [Prod.norm_def]; exact le_max_right _ _)
          rw [iteratedFDeriv_eq_zero_of_norm_gt hsupp m hgt]
          simp
      refine (norm_integral_le_of_norm_le hg (ae_of_all _ hpt)).trans ?_
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      exact le_of_eq (by ring)
    have hge : 1 ≤ (1 + R) ^ ((d : ℝ) + 2) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
      rw [Real.rpow_neg hy1.le, ← div_eq_mul_inv]
      rw [one_le_div (by positivity)]
      exact Real.rpow_le_rpow hy1.le (by linarith) (by positivity)
    calc ‖iteratedFDeriv ℝ m (spatialDensity φ) y‖ ≤ M * volume.real (closedBall (0 : Pos d) R) := hbound
      _ = M * volume.real (closedBall (0 : Pos d) R) * 1 := (mul_one _).symm
      _ ≤ M * volume.real (closedBall (0 : Pos d) R) *
          ((1 + R) ^ ((d : ℝ) + 2) * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hge (mul_nonneg hM0 hV0)
      _ = _ := by ring
  · -- outside: the density vanishes near `y`
    have hz : iteratedFDeriv ℝ m (spatialDensity φ) y = 0 := by
      ext e
      rw [KineticRiesz.Impl.LaneD.L4Mol.iteratedFDeriv_spatialDensity_apply hφ hdec m y e]
      have h0 : ∀ v : Pos d, iteratedFDeriv ℝ m φ (y, v) = 0 := fun v =>
        iteratedFDeriv_eq_zero_of_norm_gt hsupp m (hyR.trans_le (by
          rw [Prod.norm_def]; exact le_max_left _ _))
      simp [h0]
    rw [hz, norm_zero]
    have := mul_nonneg (mul_nonneg hM0 hV0) hw0
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring

/-- Field bound (`C^6`) from a support radius and `C^7` bounds; `K` from lane D's FieldQuant. -/
theorem field_bound_of_supp {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      ∀ R M : ℝ, 0 ≤ R → tsupport φ ⊆ closedBall 0 R →
        (∀ j ≤ 7, ∀ z, ‖iteratedFDeriv ℝ j φ z‖ ≤ M) →
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s φ) x‖ ≤
          K * (M * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2)) := by
  obtain ⟨K, hK0, hK⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le hs
  refine ⟨K, hK0, fun φ hφ hdec R M hR hsupp hM j hj x => ?_⟩
  exact hK φ hφ hdec j _ (fun y => norm_iteratedFDeriv_spatialDensity_le_of_supp hφ hdec hR hsupp (j + 1)
    (hM (j + 1) (by omega)) y) x

theorem norm_frameLm_le (μ : ℝ) : ‖(frameLm μ : Phase d →L[ℝ] Phase d)‖ ≤ |μ| + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [frameLm_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
  have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
  have h0 : 0 ≤ max ‖z.1‖ ‖z.2‖ := (norm_nonneg _).trans h1
  refine max_le ?_ ?_
  · nlinarith [abs_nonneg μ]
  · nlinarith [abs_nonneg μ]

/-- The frame shift of a component at time `t`. -/
@[expose] noncomputable def frameSh (ℓ : ℝ) (c p : Pos d) (t : ℝ) : Phase d :=
  (-(ℓ⁻¹ • c) - (t / ℓ) • p, -p)

theorem frame_inv_fst {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) (t : ℝ) (z : Phase d) :
    ℓ • (frameLm ℓ⁻¹ z + frameSh ℓ c p t).1 + c + t • p = z.1 := by
  have e : ℓ * (t / ℓ) = t := by field_simp
  simp only [frameLm_apply, frameSh, Prod.fst_add]
  rw [smul_add, smul_sub, smul_neg, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul,
    one_smul, e]
  abel

theorem frame_inv_snd (ℓ : ℝ) (c p : Pos d) (t : ℝ) (z : Phase d) :
    (frameLm ℓ⁻¹ z + frameSh ℓ c p t).2 + p = z.2 := by
  simp only [frameLm_apply, frameSh, Prod.snd_add]
  abel

/-- A function equals its frame rescaling read back at the frame point. -/
theorem eq_frame {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) (φ : ℝ → Phase d → ℝ) (t : ℝ) (z : Phase d) :
    φ t z = (ℓ ^ d)⁻¹ * frameScale ℓ c p φ (t / ℓ) (frameLm ℓ⁻¹ z + frameSh ℓ c p t) := by
  have e1 : t / ℓ * ℓ = t := by field_simp
  have e2 : ((ℓ • ((frameLm ℓ⁻¹ z + frameSh ℓ c p t).1 + ℓ⁻¹ • c + (t / ℓ) • p),
      (frameLm ℓ⁻¹ z + frameSh ℓ c p t).2 + p) : Phase d) = z := by
    have h1 := frame_inv_fst hℓ c p t z
    have h2 := frame_inv_snd ℓ c p t z
    have e3 : ℓ • ((frameLm ℓ⁻¹ z + frameSh ℓ c p t).1 + ℓ⁻¹ • c + (t / ℓ) • p) =
        ℓ • (frameLm ℓ⁻¹ z + frameSh ℓ c p t).1 + c + t • p := by
      have e : ℓ * (t / ℓ) = t := by field_simp
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, e]
    rw [e3, h1, h2]
  simp only [frameScale]
  rw [e1, e2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hℓ.ne'), one_mul]

/-- `C^k` bound of a normalized sum of affinely rescaled profiles. -/
theorem norm_iteratedFDeriv_frameSum_le {L : ℕ} {ψ : Fin L → Phase d → ℝ}
    (hψ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i)) (c₀ μ : ℝ) (sh : Fin L → Phase d) {k : ℕ}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i y, ‖iteratedFDeriv ℝ k (ψ i) y‖ ≤ M) (z : Phase d) :
    ‖iteratedFDeriv ℝ k (fun z => (1 / (L : ℝ)) * ∑ i, c₀ * ψ i (frameLm μ z + sh i)) z‖ ≤
      |c₀| * (|μ| + 1) ^ k * M := by
  have hj : ∀ i, ContDiff ℝ k (fun z => c₀ * ψ i (frameLm μ z + sh i)) := fun i =>
    (contDiff_const.mul ((hψ i).comp ((frameLm μ).contDiff.add contDiff_const))).of_le
      (by exact_mod_cast le_top)
  have e : (fun z => (1 / (L : ℝ)) * ∑ i, c₀ * ψ i (frameLm μ z + sh i)) =
      (1 / (L : ℝ)) • fun z => ∑ i, c₀ * ψ i (frameLm μ z + sh i) := by
    funext z; rw [Pi.smul_apply, smul_eq_mul]
  have hsum : ContDiff ℝ k (fun z => ∑ i, c₀ * ψ i (frameLm μ z + sh i)) := ContDiff.sum fun i _ => hj i
  rw [e, iteratedFDeriv_const_smul_apply hsum.contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun i _ => (hj i).contDiffAt)]
  have hX0 : 0 ≤ |c₀| * (|μ| + 1) ^ k * M := by positivity
  have hterm : ∀ i, ‖iteratedFDeriv ℝ k (fun z => c₀ * ψ i (frameLm μ z + sh i)) z‖ ≤
      |c₀| * (|μ| + 1) ^ k * M := by
    intro i
    refine (norm_iteratedFDeriv_affine_le (hψ i) c₀ (frameLm μ) (sh i) k z).trans ?_
    have h1 : ‖(frameLm μ : Phase d →L[ℝ] Phase d)‖ ^ k ≤ (|μ| + 1) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_frameLm_le μ) k
    have h2 := hM i (frameLm μ z + sh i)
    have h3 : 0 ≤ |c₀| := abs_nonneg _
    have h4 : 0 ≤ ‖(frameLm μ : Phase d →L[ℝ] Phase d)‖ ^ k := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (norm_nonneg _) (by positivity)
  rw [norm_smul]
  have hS : ‖∑ i, iteratedFDeriv ℝ k (fun z => c₀ * ψ i (frameLm μ z + sh i)) z‖ ≤
      (L : ℝ) * (|c₀| * (|μ| + 1) ^ k * M) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, mul_zero]
    exact hX0
  · have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    calc ‖(1 / (L : ℝ))‖ * ‖∑ i, iteratedFDeriv ℝ k (fun z => c₀ * ψ i (frameLm μ z + sh i)) z‖
        ≤ ‖(1 / (L : ℝ))‖ * ((L : ℝ) * (|c₀| * (|μ| + 1) ^ k * M)) :=
          mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = |c₀| * (|μ| + 1) ^ k * M := by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp

/-- Support radius and field bound of a normalized sum of frame profiles at time `t`, `|t| ≤ Aℓ`. -/
theorem bounds_of_frame {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ} {ℓ : ℝ}, 0 < ℓ → ∀ (ϖ : Fin L → Pos d × Pos d) (ψ : Fin L → Phase d → ℝ)
      (t r P A Mψ R1 R2 : ℝ), (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i)) → 0 ≤ Mψ →
      (∀ i, ∀ j ≤ 7, ∀ y, ‖iteratedFDeriv ℝ j (ψ i) y‖ ≤ Mψ) → 0 ≤ R1 → 0 ≤ R2 →
      (∀ i y, ψ i y ≠ 0 → ‖y.1‖ ≤ R1 ∧ ‖y.2‖ ≤ R2) → 0 ≤ r → 0 ≤ P → 0 ≤ A →
      (∀ i, ‖(ϖ i).1‖ ≤ r) → (∀ i, ‖(ϖ i).2‖ ≤ P) → |t| ≤ A * ℓ →
      ∀ φ : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      (∀ z, φ z = (1 / (L : ℝ)) * ∑ i, (ℓ ^ d)⁻¹ *
        ψ i (frameLm ℓ⁻¹ z + frameSh ℓ (ϖ i).1 (ϖ i).2 t)) →
      tsupport φ ⊆ closedBall 0 (ℓ * R1 + r + A * ℓ * P + (R2 + P)) ∧
      ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s φ) x‖ ≤
        K * ((ℓ ^ d)⁻¹ * (ℓ⁻¹ + 1) ^ 7 * Mψ *
          volume.real (closedBall (0 : Pos d) (ℓ * R1 + r + A * ℓ * P + (R2 + P))) *
          (1 + (ℓ * R1 + r + A * ℓ * P + (R2 + P))) ^ ((d : ℝ) + 2)) := by
  obtain ⟨K, hK0, hK⟩ := field_bound_of_supp hs
  refine ⟨K, hK0, ?_⟩
  intro L ℓ hℓ ϖ ψ t r P A Mψ R1 R2 hψ hMψ hψM hR1 hR2 hψS hr hP hA hc hp ht φ hφ hdec hφeq
  set Rz := ℓ * R1 + r + A * ℓ * P + (R2 + P) with hRz
  have hAℓ : 0 ≤ A * ℓ := mul_nonneg hA hℓ.le
  have hRz0 : 0 ≤ Rz := by positivity
  have hφf : φ = fun z => (1 / (L : ℝ)) * ∑ i, (ℓ ^ d)⁻¹ *
      ψ i (frameLm ℓ⁻¹ z + frameSh ℓ (ϖ i).1 (ϖ i).2 t) := funext hφeq
  -- support
  have hsupp : tsupport φ ⊆ closedBall 0 Rz := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [Function.mem_support, hφeq] at hz
    have hz' : ∑ i, (ℓ ^ d)⁻¹ * ψ i (frameLm ℓ⁻¹ z + frameSh ℓ (ϖ i).1 (ϖ i).2 t) ≠ 0 :=
      right_ne_zero_of_mul hz
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
    obtain ⟨hy1, hy2⟩ := hψS i _ (right_ne_zero_of_mul hi)
    set y := frameLm ℓ⁻¹ z + frameSh ℓ (ϖ i).1 (ϖ i).2 t with hy
    have hz1 := frame_inv_fst hℓ (ϖ i).1 (ϖ i).2 t z
    have hz2 := frame_inv_snd ℓ (ϖ i).1 (ϖ i).2 t z
    rw [← hy] at hz1 hz2
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    have htp : ‖t • (ϖ i).2‖ ≤ A * ℓ * P := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht (hp i) (norm_nonneg _) hAℓ
    have hn1 : ‖z.1‖ ≤ ℓ * R1 + r + A * ℓ * P := by
      rw [← hz1]
      calc ‖ℓ • y.1 + (ϖ i).1 + t • (ϖ i).2‖ ≤ ‖ℓ • y.1‖ + ‖(ϖ i).1‖ + ‖t • (ϖ i).2‖ := norm_add₃_le
        _ ≤ ℓ * R1 + r + A * ℓ * P := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
          have := mul_le_mul_of_nonneg_left hy1 hℓ.le
          linarith [hc i]
    have hn2 : ‖z.2‖ ≤ R2 + P := by
      rw [← hz2]
      exact (norm_add_le _ _).trans (add_le_add hy2 (hp i))
    refine max_le ?_ ?_
    · linarith
    · have : 0 ≤ ℓ * R1 + r + A * ℓ * P := by positivity
      linarith
  -- `C^7` bound
  have hCk : ∀ j ≤ 7, ∀ z, ‖iteratedFDeriv ℝ j φ z‖ ≤ (ℓ ^ d)⁻¹ * (ℓ⁻¹ + 1) ^ 7 * Mψ := by
    intro j hj z
    rw [hφf]
    refine (norm_iteratedFDeriv_frameSum_le hψ (ℓ ^ d)⁻¹ ℓ⁻¹ (fun i => frameSh ℓ (ϖ i).1 (ϖ i).2 t) hMψ
      (fun i y => hψM i j hj y) z).trans ?_
    rw [abs_of_pos (inv_pos.2 hℓ), abs_of_pos (inv_pos.2 (pow_pos hℓ d))]
    have h1 : (ℓ⁻¹ + 1) ^ j ≤ (ℓ⁻¹ + 1) ^ 7 :=
      pow_le_pow_right₀ (by linarith [inv_pos.2 hℓ]) hj
    have h2 : 0 ≤ (ℓ ^ d)⁻¹ := (inv_pos.2 (pow_pos hℓ d)).le
    gcongr
  exact ⟨hsupp, hK φ hφ hdec Rz _ hRz0 hsupp hCk⟩

end KineticRiesz.Impl.LaneH.G4b
