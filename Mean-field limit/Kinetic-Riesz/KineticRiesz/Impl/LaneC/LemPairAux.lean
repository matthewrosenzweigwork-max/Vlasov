module

public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneD.PairParams
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# lem:pair assembly helpers (Lane C)

Row 2: `K^{[R]}` is `C R^{-2-s}`-Lipschitz. Row 7: uniqueness of the pair path, the `d ≠ 2` path
from `Z`, and existence by Picard-Lindelöf on windows of length `≤ 1/2`.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-! ### Row 2: `K^{[R]}` is globally Lipschitz with constant `C R^{-2-s}` (l.1287-1289) -/

theorem kernel_norm_le_of_ge {K : Pos d → Pos d} {s CK R : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hK : KernelBounds s CK K) (j : ℕ) (hj : j ≤ 2) (hR : 0 < R) (hR1 : R ≤ 1) {y : Pos d}
    (hy : R ≤ ‖y‖) : ‖iteratedFDeriv ℝ j K y‖ ≤ CK * R ^ (-(1 + s + j)) := by
  have hKj := hK j hj
  have hCK : 0 ≤ CK := by
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (hKj.2 e he.ge)
  have hRp : 1 ≤ R ^ (-(1 + s + j)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  by_cases hy1 : ‖y‖ ≤ 1
  · refine (hKj.1 y (hR.trans_le hy) hy1).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR hy (by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith)) hCK
  · push_neg at hy1
    calc ‖iteratedFDeriv ℝ j K y‖ ≤ CK := hKj.2 y hy1.le
      _ ≤ CK * R ^ (-(1 + s + j)) := le_mul_of_one_le_right hCK hRp

theorem lipschitz_KR (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      LipschitzWith (Real.toNNReal (C * R ^ (-(2 + s)))) (KR K χ R) := by
  have hCK : 0 ≤ CK := by
    have hK0 := (hK 0 (Nat.zero_le _)).2
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (hK0 e he.ge)
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 2) (fun x hx => ?_)
    exact hχ.2.2.2.2 x (by simpa using hx)
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨Mχ, hMχ⟩ := (hχd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hχs.fderiv (𝕜 := ℝ))
  have hMχ0 : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
  refine ⟨CK * (1 + Mχ), mul_nonneg hCK (by linarith), fun R hR hR1 => ?_⟩
  unfold KR
  split_ifs with h2
  swap
  · exact (LipschitzWith.const (0 : Pos d)).weaken bot_le
  set c : Pos d → ℝ := fun y => 1 - χ (R⁻¹ • y) with hc
  have hcd : ∀ y, HasFDerivAt c (-((fderiv ℝ χ (R⁻¹ • y)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Pos d)))) y := by
    intro y
    have h1 : HasFDerivAt (fun y : Pos d => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) y :=
      (hasFDerivAt_id y).const_smul R⁻¹
    have h2 := ((hχd.differentiable one_ne_zero) (R⁻¹ • y)).hasFDerivAt.comp y h1
    exact h2.const_sub 1
  have hzero : ∀ y : Pos d, ‖y‖ < R → c y = 0 := by
    intro y hy
    have : χ (R⁻¹ • y) = 1 := hχ.2.2.2.1 _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
      rwa [inv_mul_lt_iff₀ hR, mul_one])
    simp [hc, this]
  have hopen : IsOpen {y : Pos d | ‖y‖ < R} := isOpen_lt continuous_norm continuous_const
  have hev : ∀ y : Pos d, ‖y‖ < R → (fun y => c y • K y) =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [hopen.mem_nhds hy] with x hx
    rw [hzero x hx, zero_smul]
  have hKd : ∀ y : Pos d, y ≠ 0 → HasFDerivAt K (fderiv ℝ K y) y := by
    intro y hy
    have hopen0 : IsOpen ({0}ᶜ : Set (Pos d)) := isOpen_compl_singleton
    exact ((hKreg.contDiffAt (hopen0.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : Differentiable ℝ (fun y => c y • K y) := by
    intro y
    by_cases hy : ‖y‖ < R
    · exact ((differentiableAt_const (0 : Pos d)).congr_of_eventuallyEq (hev y hy))
    · have hy0 : y ≠ 0 := by
        intro h; apply hy; rw [h, norm_zero]; exact hR
      exact ((hcd y).smul (hKd y hy0)).differentiableAt
  refine lipschitzWith_of_nnnorm_fderiv_le hdiff (fun y => ?_)
  show ‖fderiv ℝ (fun y => c y • K y) y‖₊ ≤ _
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  by_cases hy : ‖y‖ < R
  · have h0 : fderiv ℝ (fun _ : Pos d => (0 : Pos d)) y = 0 := (hasFDerivAt_const 0 y).fderiv
    rw [(hev y hy).fderiv_eq, h0, norm_zero]
    exact mul_nonneg (mul_nonneg hCK (by linarith)) (by positivity)
  · push_neg at hy
    have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hy; linarith
    have hfd : HasFDerivAt (fun y => c y • K y) (c y • fderiv ℝ K y +
        (-((fderiv ℝ χ (R⁻¹ • y)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Pos d)))).smulRight
          (K y)) y := (hcd y).smul (hKd y hy0)
    rw [hfd.fderiv]
    have hcy : |c y| ≤ 1 := by
      have := radialCutoff_mem_Icc hχ (R⁻¹ • y)
      rw [abs_le]; constructor <;> simp only [hc] <;> linarith [this.1, this.2]
    have hK0 := kernel_norm_le_of_ge hd hs hK 0 (by norm_num) hR hR1 hy
    have hK1 := kernel_norm_le_of_ge hd hs hK 1 (by norm_num) hR hR1 hy
    rw [norm_iteratedFDeriv_zero] at hK0
    rw [norm_iteratedFDeriv_one] at hK1
    have hc' : ‖-((fderiv ℝ χ (R⁻¹ • y)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Pos d)))‖ ≤
        Mχ * R⁻¹ := by
      rw [norm_neg]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul (hMχ _) ?_ (norm_nonneg _) hMχ0
      refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
      exact mul_le_of_le_one_right (inv_pos.2 hR).le ContinuousLinearMap.norm_id_le
    have hpow : R⁻¹ * R ^ (-(1 + s + ((0 : ℕ) : ℝ))) = R ^ (-(2 + s)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR]; congr 1; push_cast; ring
    have hpow1 : R ^ (-(1 + s + ((1 : ℕ) : ℝ))) = R ^ (-(2 + s)) := by
      congr 1; push_cast; ring
    rw [hpow1] at hK1
    have hRp : 0 ≤ R ^ (-(2 + s)) := by positivity
    calc ‖c y • fderiv ℝ K y + (-((fderiv ℝ χ (R⁻¹ • y)).comp
            (R⁻¹ • ContinuousLinearMap.id ℝ (Pos d)))).smulRight (K y)‖
        ≤ |c y| * ‖fderiv ℝ K y‖ + (Mχ * R⁻¹) * ‖K y‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
      _ ≤ 1 * (CK * R ^ (-(2 + s))) + (Mχ * R⁻¹) * (CK * R ^ (-(1 + s + ((0 : ℕ) : ℝ)))) := by
          gcongr
      _ = CK * (1 + Mχ) * R ^ (-(2 + s)) := by
          rw [← hpow]; ring

end KineticRiesz.Impl.LaneC.LemPairAux

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-! ### Row 7: uniqueness of the pair path and the `d ≥ 3` path from `Z` -/

/-- The full pair vector field on `Phase d × Phase d` (l.1278-1285). -/
@[expose] noncomputable def pairField (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (N : ℕ) (R u : ℝ) (zz : Phase d × Phase d) : Phase d × Phase d :=
  ((zz.1.2, (pairForce K χ f N R u (zz.1.1, zz.2.1)).1),
    (zz.2.2, (pairForce K χ f N R u (zz.1.1, zz.2.1)).2))

theorem pairField_lip {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u : ℝ} {L LR : ℝ≥0} (hF : LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) :
    LipschitzWith (max 1 (L + 2 * LR)) (pairField K χ f N R u) := by
  refine LipschitzWith.of_dist_le_mul fun zz zz' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc1 : ((N : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hn := norm_nonneg (zz - zz')
  have p11 : ‖zz.1.1 - zz'.1.1‖ ≤ ‖zz - zz'‖ := by
    have h1 := norm_fst_le (zz.1 - zz'.1); have h2 := norm_fst_le (zz - zz')
    simp only [Prod.fst_sub] at h1 h2; exact h1.trans h2
  have p21 : ‖zz.2.1 - zz'.2.1‖ ≤ ‖zz - zz'‖ := by
    have h1 := norm_fst_le (zz.2 - zz'.2); have h2 := norm_snd_le (zz - zz')
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2; exact h1.trans h2
  have p12 : ‖zz.1.2 - zz'.1.2‖ ≤ ‖zz - zz'‖ := by
    have h1 := norm_snd_le (zz.1 - zz'.1); have h2 := norm_fst_le (zz - zz')
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2; exact h1.trans h2
  have p22 : ‖zz.2.2 - zz'.2.2‖ ≤ ‖zz - zz'‖ := by
    have h1 := norm_snd_le (zz.2 - zz'.2); have h2 := norm_snd_le (zz - zz')
    simp only [Prod.snd_sub] at h1 h2; exact h1.trans h2
  have hX : ‖((zz.1.1, zz.2.1) : Pos d × Pos d) - (zz'.1.1, zz'.2.1)‖ ≤ ‖zz - zz'‖ := by
    rw [Prod.mk_sub_mk]; exact norm_prod_le_iff.2 ⟨p11, p21⟩
  have hF' := pairForce_lip (u := u) (N := N) (R := R) (f := f) hF hKR hN
    (zz'.1.1, zz'.2.1) (zz.1.1, zz.2.1)
  have hc : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) ≤ ((max 1 (L + 2 * LR) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_max]; push_cast
    refine le_trans ?_ (le_max_right _ _)
    have : ((N : ℝ) - 1)⁻¹ * LR ≤ LR := mul_le_of_le_one_left LR.2 hc1
    linarith
  have h1 : (1 : ℝ) ≤ ((max 1 (L + 2 * LR) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_max]; exact le_max_left _ _
  have hFb : ‖pairForce K χ f N R u (zz.1.1, zz.2.1) - pairForce K χ f N R u (zz'.1.1, zz'.2.1)‖
      ≤ ((max 1 (L + 2 * LR) : ℝ≥0) : ℝ) * ‖zz - zz'‖ :=
    hF'.trans (mul_le_mul hc hX (norm_nonneg _) (by positivity))
  have hv1 := p12.trans (le_mul_of_one_le_left hn h1)
  have hv2 := p22.trans (le_mul_of_one_le_left hn h1)
  have hF1 := (norm_fst_le _).trans hFb
  have hF2 := (norm_snd_le _).trans hFb
  exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hv1, hF1⟩, norm_prod_le_iff.2 ⟨hv2, hF2⟩⟩

theorem isPairPath_hasDeriv_pairField {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t : ℝ} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P) (zz : Phase d × Phase d) :
    ∀ u ∈ Icc u₀ t, HasDerivWithinAt (P zz) (pairField K χ f N R u (P zz u)) (Icc u₀ t) u :=
  fun u hu => (hP zz).2 u hu

theorem pairPath_unique {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t : ℝ} {L LR : ℝ≥0} {P P' : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hF : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hP : IsPairPath K χ f N R u₀ t P) (hP' : IsPairPath K χ f N R u₀ t P') :
    ∀ zz, ∀ u ∈ Icc u₀ t, P' zz u = P zz u := by
  intro zz u hu
  have key := dist_le_backward_ODE (v := pairField K χ f N R) (K := max 1 (L + 2 * LR))
    (εf := 0) (εg := 0) (δ := 0)
    (fun u hu => pairField_lip (hF u hu) hKR hN) (isPairPath_hasDeriv_pairField hP' zz)
    (fun _ _ => by rw [dist_self]) (isPairPath_hasDeriv_pairField hP zz)
    (fun _ _ => by rw [dist_self]) (by rw [(hP zz).1, (hP' zz).1, dist_self]) u hu
  have h0 := gronwallBound_zero_le (K := ((max 1 (L + 2 * LR) : ℝ≥0) : ℝ)) (ε := 0)
    (x := t - u) (NNReal.coe_nonneg _) le_rfl (by linarith [hu.2])
  rw [add_zero] at key
  have : dist (P' zz u) (P zz u) ≤ 0 := by
    refine key.trans (h0.trans ?_); simp
  exact dist_le_zero.1 this

/-- For `d ≠ 2`, `K^{[R]} = 0` and the pair path is `(Z_{u,t} z₁, Z_{u,t} z₂)` (l.1283-1285). -/
theorem isPairPath_of_flow (hd2 : d ≠ 2) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t : ℝ} {T : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (hu₀ : 0 ≤ u₀)
    (ht : t ∈ Icc (0 : ℝ) T) :
    IsPairPath K χ f N R u₀ t (fun zz u =>
      (Z (projIcc 0 (T : ℝ) T.2 u) ⟨t, ht⟩ zz.1, Z (projIcc 0 (T : ℝ) T.2 u) ⟨t, ht⟩ zz.2)) := by
  set tt : Icc (0 : ℝ) T := ⟨t, ht⟩
  have hsub : Icc u₀ t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc hu₀ ht.2
  have hKR : ∀ y, KR K χ R y = 0 := fun y => by simp [KR, hd2]
  intro zz
  refine ⟨?_, fun u hu => ?_⟩
  · have hp : projIcc 0 (T : ℝ) T.2 t = tt := projIcc_of_mem _ ht
    simp only [hp, (hZ tt zz.1).1, (hZ tt zz.2).1]
  · have huT : u ∈ Icc 0 (T : ℝ) := hsub hu
    have hp : projIcc 0 (T : ℝ) T.2 u = ⟨u, huT⟩ := projIcc_of_mem _ huT
    have h1 := ((hZ tt zz.1).2 ⟨u, huT⟩).mono hsub
    have h2 := ((hZ tt zz.2).2 ⟨u, huT⟩).mono hsub
    simp only [hp, hKR, smul_zero, add_zero]
    exact h1.prodMk h2

end KineticRiesz.Impl.LaneC.LemPairAux

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- Existence of the pair path on a window of length `≤ 1/2` (Picard-Lindelöf; l.1278-1285),
from a uniform Lipschitz/sup bound on the force, its continuity in time, and the Lipschitz/sup
bounds of `K^{[R]}`. -/
theorem exists_pairPath {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t B : ℝ} {L LR : ℝ≥0} (hN : 2 ≤ N) (hut : u₀ ≤ t) (hh : t - u₀ ≤ 1 / 2)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hFb : ∀ u ∈ Icc u₀ t, ∀ x, ‖vlasovForce K (f u) x‖ ≤ B)
    (hFc : ∀ x, ContinuousOn (fun u => vlasovForce K (f u) x) (Icc u₀ t))
    (hKR : LipschitzWith LR (KR K χ R)) (hKRb : ∀ y, ‖KR K χ R y‖ ≤ B) :
    ∃ P : Phase d × Phase d → ℝ → Phase d × Phase d, IsPairPath K χ f N R u₀ t P := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hKRb 0)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc1 : ((N : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hex : ∀ zz : Phase d × Phase d, ∃ α : ℝ → Phase d × Phase d, α t = zz ∧
      ∀ u ∈ Icc u₀ t, HasDerivWithinAt α (pairField K χ f N R u (α u)) (Icc u₀ t) u := by
    intro zz
    set t₀ : Icc u₀ t := ⟨t, hut, le_rfl⟩
    set a : ℝ≥0 := ⟨‖zz‖ + 2 * B, by positivity⟩
    set Lb : ℝ≥0 := ⟨‖zz‖ + a + 2 * B, by positivity⟩
    have hPL : IsPicardLindelof (pairField K χ f N R) t₀ zz a 0 Lb (max 1 (L + 2 * LR)) := by
      refine ⟨fun u hu => (pairField_lip (hF u hu) hKR hN).lipschitzOnWith, fun x _ => ?_,
        fun u hu x hx => ?_, ?_⟩
      · exact (continuousOn_const.prodMk ((hFc x.1.1).add continuousOn_const)).prodMk
          (continuousOn_const.prodMk ((hFc x.2.1).add continuousOn_const))
      · have hxn : ‖x‖ ≤ ‖zz‖ + a := by
          have := norm_le_of_mem_closedBall hx
          simpa using this
        have hcomp : ∀ y y' : Pos d,
            ‖vlasovForce K (f u) y + ((N : ℝ) - 1)⁻¹ • KR K χ R y'‖ ≤ 2 * B := by
          intro y y'
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
          have := mul_le_mul hc1 (hKRb y') (norm_nonneg _) zero_le_one
          linarith [hFb u hu y]
        have p12 : ‖x.1.2‖ ≤ ‖x‖ := (norm_snd_le _).trans (norm_fst_le _)
        have p22 : ‖x.2.2‖ ≤ ‖x‖ := (norm_snd_le _).trans (norm_snd_le _)
        have hLb : (Lb : ℝ) = ‖zz‖ + a + 2 * B := rfl
        rw [hLb]
        refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
        · exact p12.trans (by linarith)
        · exact (hcomp _ _).trans (by linarith [norm_nonneg x])
        · exact p22.trans (by linarith)
        · exact (hcomp _ _).trans (by linarith [norm_nonneg x])
      · have ha : (a : ℝ) = ‖zz‖ + 2 * B := rfl
        have hLb : (Lb : ℝ) = ‖zz‖ + a + 2 * B := rfl
        simp only [t₀, sub_self, NNReal.coe_zero, sub_zero]
        rw [max_eq_right (by linarith), hLb, ha]
        have h0 : 0 ≤ t - u₀ := by linarith
        nlinarith [norm_nonneg zz]
    obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hα⟩
  choose P hP using hex
  exact ⟨P, fun zz => ⟨(hP zz).1, (hP zz).2⟩⟩

end KineticRiesz.Impl.LaneC.LemPairAux
