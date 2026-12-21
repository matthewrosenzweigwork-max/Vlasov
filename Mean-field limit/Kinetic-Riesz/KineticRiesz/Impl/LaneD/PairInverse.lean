module

public import KineticRiesz.Impl.LaneD.PairSection
public import KineticRiesz.Impl.LaneD.PairThetaLip

/-!
# th:failure (i), I1-pos step L4 (Fi2): Lipschitz left inverse of the central-phase map

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (L4); route PRD-55 (N4-N6).

Source l.5841-5866: from the closest-approach phase `(r₀ A, v₀ B)` and time `τ`,
`p² = v₀² + 2κ/(s r₀^s)`, `η = (2κ/(s r₀^s))/p²`, `u₀ = -τ p / r₀`, and `n± = ±cos θ A + sin θ B`
with `θ = θ(η)` (eq:angle).

* `secParam`: the explicit map `(closest-approach phase, τ) ↦ k`; `secParam_eq` recovers `k`;
* `contDiffOn_secParam`: `C¹` on `{y ≠ 0, v ≠ 0}`, hence Lipschitz on the compact section box;
* `qParam_lip`: `k ↦ (p, n₋, n₊, u₀)` is Lipschitz on `η ∈ [a,b]` (thetaPos Lipschitz, N5);
* `central_inverse_lip` (L4 headline): `|q - q'| ≤ L |w 0 0 - w' 0 0|` on the parameter box;
* `central_norm_le`: `|w 0 0| ≤ R` on the parameter box.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairInverse

open Set Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneD.PairSection

/-- `(closest-approach phase, τ) ↦ (p, η, A, B, u₀)`. -/
@[expose] def secParam {d : ℕ} (s κ : ℝ) (c : Phase d × ℝ) : PairParam d :=
  (Real.sqrt (‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s)),
    2 * κ / (s * ‖c.1.1‖ ^ s) / (‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s)),
    ‖c.1.1‖⁻¹ • c.1.1, ‖c.1.2‖⁻¹ • c.1.2,
    -(c.2 * Real.sqrt (‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s)) / ‖c.1.1‖))

/-- `k ↦ q = (p, n₋, n₊, u₀)`. -/
@[expose] def qParam {d : ℕ} (s : ℝ) (k : PairParam d) : ℝ × Pos d × Pos d × ℝ :=
  (k.1, pairNMinus s k, pairNPlus s k, k.2.2.2.2)

variable {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}

theorem secParam_eq (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) :
    secParam s (pairKappa s lam N)
      (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0, pairTau s lam N k.1 k.2.1 k.2.2.2.2) = k := by
  obtain ⟨hp, he, -, hA, hB, -⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hr := pairR0_pos (s := s) hlam hN hp (fun _ => he0) hs.le
  have hkap := pairKappa_pos (s := s) hlam hN
  have hsq : 0 < Real.sqrt (1 - k.2.1) := Real.sqrt_pos.2 (by linarith)
  have hv : pairV0 s lam N k.1 k.2.1 = k.1 * Real.sqrt (1 - k.2.1) := by
    simp only [pairV0, ite_s hs]
  have hv0 : 0 < pairV0 s lam N k.1 k.2.1 := by rw [hv]; positivity
  have hrs : pairR0 s lam N k.1 k.2.1 ^ s = 2 * pairKappa s lam N / (s * k.1 ^ 2 * k.2.1) := by
    have h := pairR0_rpow_neg hs hlam hN hp he0
    rw [Real.rpow_neg hr.le] at h
    rw [← inv_inv (pairR0 s lam N k.1 k.2.1 ^ s), h, inv_div]
  have hK : 2 * pairKappa s lam N / (s * pairR0 s lam N k.1 k.2.1 ^ s) = k.1 ^ 2 * k.2.1 := by
    rw [hrs]; field_simp
  have hnA : ‖pairR0 s lam N k.1 k.2.1 • k.2.2.1‖ = pairR0 s lam N k.1 k.2.1 := by
    rw [norm_smul, hA, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hnB : ‖pairV0 s lam N k.1 k.2.1 • k.2.2.2.1‖ = pairV0 s lam N k.1 k.2.1 := by
    rw [norm_smul, hB, mul_one, Real.norm_eq_abs, abs_of_pos hv0]
  have hS : pairV0 s lam N k.1 k.2.1 ^ 2 + k.1 ^ 2 * k.2.1 = k.1 ^ 2 := by
    rw [hv, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsqrt : Real.sqrt (k.1 ^ 2) = k.1 := Real.sqrt_sq hp.le
  rw [(pair_tau_eq hw).1]
  simp only [secParam, hnA, hnB, hK, hS, hsqrt]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · show k.1 ^ 2 * k.2.1 / k.1 ^ 2 = k.2.1
    field_simp
  · show (pairR0 s lam N k.1 k.2.1)⁻¹ • pairR0 s lam N k.1 k.2.1 • k.2.2.1 = k.2.2.1
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · show (pairV0 s lam N k.1 k.2.1)⁻¹ • pairV0 s lam N k.1 k.2.1 • k.2.2.2.1 = k.2.2.2.1
    rw [smul_smul, inv_mul_cancel₀ hv0.ne', one_smul]
  · show -(pairTau s lam N k.1 k.2.1 k.2.2.2.2 * k.1 / pairR0 s lam N k.1 k.2.1) = k.2.2.2.2
    simp only [pairTau, ite_s hs]
    field_simp

theorem contDiffOn_secParam (hs : 0 < s) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (secParam (d := d) s κ) {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0} := by
  intro c hc
  refine ContDiffAt.contDiffWithinAt ?_
  have h11 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.1.1) c := by fun_prop
  have h12 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.1.2) c := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.2) c := by fun_prop
  have hr0 : 0 < ‖c.1.1‖ := norm_pos_iff.2 hc.1
  have hv0 : 0 < ‖c.1.2‖ := norm_pos_iff.2 hc.2
  have hr : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => ‖c.1.1‖) c := h11.norm ℝ hc.1
  have hv : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => ‖c.1.2‖) c := h12.norm ℝ hc.2
  have hrs : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => ‖c.1.1‖ ^ s) c :=
    hr.rpow_const_of_ne hr0.ne'
  have hden : s * ‖c.1.1‖ ^ s ≠ 0 := (mul_pos hs (Real.rpow_pos_of_pos hr0 s)).ne'
  have hK : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => 2 * κ / (s * ‖c.1.1‖ ^ s)) c :=
    contDiffAt_const.div (contDiffAt_const.mul hrs) hden
  have hKpos : 0 < 2 * κ / (s * ‖c.1.1‖ ^ s) := by
    have := Real.rpow_pos_of_pos hr0 s
    positivity
  have hSpos : 0 < ‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s) := by positivity
  have hS : ContDiffAt ℝ 1
      (fun c : Phase d × ℝ => ‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s)) c :=
    (h12.norm_sq ℝ).add hK
  have hp : ContDiffAt ℝ 1
      (fun c : Phase d × ℝ => Real.sqrt (‖c.1.2‖ ^ 2 + 2 * κ / (s * ‖c.1.1‖ ^ s))) c :=
    hS.sqrt hSpos.ne'
  unfold secParam
  exact hp.prodMk ((hK.div hS hSpos.ne').prodMk (((hr.inv hr0.ne').smul h11).prodMk
    (((hv.inv hv0.ne').smul h12).prodMk ((h2.mul hp).div hr hr0.ne').neg)))

theorem dist_fst_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (x y : α × β) :
    dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _

theorem dist_snd_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (x y : α × β) :
    dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _

theorem norm_frame_sub_le {A B A' B' : Pos d} {c c' σ σ' : ℝ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hc : |c'| ≤ 1) (hσ : |σ'| ≤ 1) :
    ‖(c • A + σ • B) - (c' • A' + σ' • B')‖ ≤ |c - c'| + |σ - σ'| + ‖A - A'‖ + ‖B - B'‖ := by
  have e : (c • A + σ • B) - (c' • A' + σ' • B') =
      (c - c') • A + c' • (A - A') + ((σ - σ') • B + σ' • (B - B')) := by
    simp only [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, hA, hB, mul_one]
  have h1 : |c'| * ‖A - A'‖ ≤ ‖A - A'‖ := mul_le_of_le_one_left (norm_nonneg _) hc
  have h2 : |σ'| * ‖B - B'‖ ≤ ‖B - B'‖ := mul_le_of_le_one_left (norm_nonneg _) hσ
  linarith

/-- `k ↦ (p, n₋, n₊, u₀)` is Lipschitz on `η ∈ [a,b] ⊂ (0,1)` with unit `A, B` (`s > 0`). -/
theorem qParam_lip (hs : 0 < s) {a b : ℝ} (ha : 0 < a) (hb : b < 1) {k k' : PairParam d}
    (he : k.2.1 ∈ Icc a b) (he' : k'.2.1 ∈ Icc a b) (hA : ‖k.2.2.1‖ = 1) (hB : ‖k.2.2.2.1‖ = 1) :
    dist (qParam s k) (qParam s k') ≤ (2 * (Real.pi / 2 / (a * (1 - b) ^ 2)) + 2) * dist k k' := by
  set Lθ := Real.pi / 2 / (a * (1 - b) ^ 2)
  have hLθ : 0 ≤ Lθ := div_nonneg Real.pi_div_two_pos.le (mul_nonneg ha.le (sq_nonneg _))
  have hδ : 0 ≤ dist k k' := dist_nonneg
  have hθ : |pairTheta s k.2.1 - pairTheta s k'.2.1| ≤ Lθ * dist k k' := by
    simp only [pairTheta, ite_s hs]
    refine (PairThetaLip.thetaPos_sub_le hs ha hb he he').trans
      (mul_le_mul_of_nonneg_left ?_ hLθ)
    rw [← Real.dist_eq]
    exact (dist_fst_le' k.2 k'.2).trans (dist_snd_le' k k')
  have hAd : ‖k.2.2.1 - k'.2.2.1‖ ≤ dist k k' := by
    rw [← dist_eq_norm]
    exact (dist_fst_le' k.2.2 k'.2.2).trans ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k'))
  have hBd : ‖k.2.2.2.1 - k'.2.2.2.1‖ ≤ dist k k' := by
    rw [← dist_eq_norm]
    exact (dist_fst_le' k.2.2.2 k'.2.2.2).trans ((dist_snd_le' k.2.2 k'.2.2).trans
      ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k')))
  have hud : dist k.2.2.2.2 k'.2.2.2.2 ≤ dist k k' :=
    (dist_snd_le' k.2.2.2 k'.2.2.2).trans ((dist_snd_le' k.2.2 k'.2.2).trans
      ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k')))
  have hpd : dist k.1 k'.1 ≤ dist k k' := dist_fst_le' k k'
  have hcos := Real.abs_cos_sub_cos_le (pairTheta s k.2.1) (pairTheta s k'.2.1)
  have hsin := Real.abs_sin_sub_sin_le (pairTheta s k.2.1) (pairTheta s k'.2.1)
  have hframe : ∀ σc : ℝ, σc = 1 ∨ σc = -1 →
      ‖((σc * Real.cos (pairTheta s k.2.1)) • k.2.2.1 + Real.sin (pairTheta s k.2.1) • k.2.2.2.1) -
        ((σc * Real.cos (pairTheta s k'.2.1)) • k'.2.2.1 +
          Real.sin (pairTheta s k'.2.1) • k'.2.2.2.1)‖ ≤ (2 * Lθ + 2) * dist k k' := by
    intro σc hσc
    have hσ1 : |σc| = 1 := by rcases hσc with h | h <;> simp [h]
    refine (norm_frame_sub_le hA hB ?_ (Real.abs_sin_le_one _)).trans ?_
    · rw [abs_mul, hσ1, one_mul]; exact Real.abs_cos_le_one _
    · rw [← mul_sub, abs_mul, hσ1, one_mul]
      nlinarith
  have hnp := hframe 1 (Or.inl rfl)
  have hnm := hframe (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hnp hnm
  simp only [qParam]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact hpd.trans (le_mul_of_one_le_left hδ (by linarith))
  · rw [dist_eq_norm]; simpa only [pairNMinus] using hnm
  · rw [dist_eq_norm]; simpa only [pairNPlus] using hnp
  · exact hud.trans (le_mul_of_one_le_left hδ (by linarith))

/-- **L4 headline.** On the parameter box (`p ∈ [pmin,pmax]`, `η ∈ [a,b] ⊂ (0,1)`, `|u₀| ≤ U`),
`|q - q'| ≤ L |w 0 0 - w' 0 0|` with `q = (p, n₋, n₊, u₀)`; `L` depends on the box only (N6). -/
theorem central_inverse_lip (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {pmin pmax a b U : ℝ}
    (hpmin : 0 < pmin) (ha : 0 < a) (hb : b < 1) :
    ∃ L : ℝ, ∀ (k k' : PairParam d) (w w' : ℝ → Config d 2),
      IsPairParamDomain s k → IsPairParamDomain s k' →
      IsPairOrbit s lam N k w → IsPairOrbit s lam N k' w' →
      k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      k'.1 ∈ Icc pmin pmax → k'.2.1 ∈ Icc a b → |k'.2.2.2.2| ≤ U →
      dist (qParam s k) (qParam s k') ≤ L * dist (w 0 0) (w' 0 0) := by
  obtain ⟨C, hC⟩ := section_dist (d := d) hs hlam hN (pmax := pmax) (U := U) hpmin ha hb
  obtain ⟨rmin, rmax, vmin, hrmin, hvmin, hbox⟩ := box_bounds hs hlam hN (pmax := pmax) hpmin ha hb
  have hkap := pairKappa_pos (s := s) hlam hN
  set T := rmax * U / pmin
  set D : Set (Phase d × ℝ) := {c | rmin ≤ ‖c.1.1‖ ∧ ‖c.1.1‖ ≤ rmax ∧ vmin ≤ ‖c.1.2‖ ∧
    ‖c.1.2‖ ≤ pmax ∧ |c.2| ≤ T}
  have hDc : IsCompact D := by
    refine isCompact_of_isClosed_isBounded ?_ ?_
    · have f1 : Continuous (fun c : Phase d × ℝ => ‖c.1.1‖) := by fun_prop
      have f2 : Continuous (fun c : Phase d × ℝ => ‖c.1.2‖) := by fun_prop
      have f3 : Continuous (fun c : Phase d × ℝ => |c.2|) := by fun_prop
      exact (isClosed_le continuous_const f1).inter ((isClosed_le f1 continuous_const).inter
        ((isClosed_le continuous_const f2).inter ((isClosed_le f2 continuous_const).inter
        (isClosed_le f3 continuous_const))))
    · refine (isBounded_closedBall (x := (0 : Phase d × ℝ)) (r := max (max rmax pmax) T)).subset
        fun c hc => mem_closedBall_zero_iff.2 ?_
      refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩
      · exact hc.2.1.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact hc.2.2.2.1.trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [Real.norm_eq_abs]; exact hc.2.2.2.2.trans (le_max_right _ _)
  have hDU : D ⊆ {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0} := fun c hc =>
    ⟨norm_pos_iff.1 (hrmin.trans_le hc.1), norm_pos_iff.1 (hvmin.trans_le hc.2.2.1)⟩
  have hU : IsOpen {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0} :=
    (isOpen_ne_fun (f := fun c : Phase d × ℝ => c.1.1) (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (f := fun c : Phase d × ℝ => c.1.2) (by fun_prop) continuous_const)
  obtain ⟨LJ, hLJ⟩ := KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open hU
    (contDiffOn_secParam (d := d) hs hkap) hDc hDU
  set Lq := 2 * (Real.pi / 2 / (a * (1 - b) ^ 2)) + 2
  have hLq : 0 ≤ Lq := by
    have : 0 ≤ Real.pi / 2 / (a * (1 - b) ^ 2) :=
      div_nonneg Real.pi_div_two_pos.le (mul_nonneg ha.le (sq_nonneg _))
    positivity
  have hmem : ∀ (k : PairParam d) (w : ℝ → Config d 2), IsPairParamDomain s k →
      IsPairOrbit s lam N k w → k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0, pairTau s lam N k.1 k.2.1 k.2.2.2.2) ∈ D := by
    intro k w hk hw hp he hu
    obtain ⟨h1, h2, h3⟩ := hbox k.1 k.2.1 hp he
    have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
    have he1 := (hk.2.1 hs).2
    have hv0 : 0 ≤ pairV0 s lam N k.1 k.2.1 := by
      simp only [pairV0, ite_s hs]; exact mul_nonneg hk.1.le (Real.sqrt_nonneg _)
    rw [(pair_tau_eq hw).1]
    simp only [D, mem_ofPred_eq, norm_smul, hk.2.2.2.1, hk.2.2.2.2.1, mul_one, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_nonneg hv0]
    refine ⟨h1, h2, h3, ?_, abs_pairTau_le hs hpmin hp.1 hr.le h2 hu⟩
    simp only [pairV0, ite_s hs]
    calc k.1 * Real.sqrt (1 - k.2.1) ≤ k.1 * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by linarith [(hk.2.1 hs).1])) hk.1.le
      _ ≤ pmax := by rw [mul_one]; exact hp.2
  refine ⟨Lq * LJ * C, ?_⟩
  intro k k' w w' hk hk' hw hw' hp he hu hp' he' hu'
  obtain ⟨hτ, hd⟩ := hC k k' w w' hk hk' hw hw' hp he hu hp' he' hu'
  have hc := hmem k w hk hw hp he hu
  have hc' := hmem k' w' hk' hw' hp' he' hu'
  have hcc : dist (w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0, pairTau s lam N k.1 k.2.1 k.2.2.2.2)
      (w' (pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2) 0, pairTau s lam N k'.1 k'.2.1 k'.2.2.2.2) ≤
      C * dist (w 0 0) (w' 0 0) := by
    rw [Prod.dist_eq]; exact max_le hd (by rw [Real.dist_eq]; exact hτ)
  calc dist (qParam s k) (qParam s k') ≤ Lq * dist k k' :=
        qParam_lip hs ha hb he he' hk.2.2.2.1 hk.2.2.2.2.1
    _ = Lq * dist (secParam s (pairKappa s lam N) _) (secParam s (pairKappa s lam N) _) := by
        rw [secParam_eq hs hlam hN hk hw, secParam_eq hs hlam hN hk' hw']
    _ ≤ Lq * (LJ * dist _ _) := mul_le_mul_of_nonneg_left (hLJ.dist_le_mul _ hc _ hc') hLq
    _ ≤ Lq * (LJ * (C * dist (w 0 0) (w' 0 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc LJ.2) hLq
    _ = Lq * LJ * C * dist (w 0 0) (w' 0 0) := by ring

/-- The time-`0` phase is bounded on the parameter box. -/
theorem central_norm_le (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N) {pmin pmax a b U : ℝ}
    (hpmin : 0 < pmin) (ha : 0 < a) (hb : b < 1) :
    ∃ R : ℝ, ∀ (k : PairParam d) (w : ℝ → Config d 2), IsPairParamDomain s k →
      IsPairOrbit s lam N k w → k.1 ∈ Icc pmin pmax → k.2.1 ∈ Icc a b → |k.2.2.2.2| ≤ U →
      ‖w 0 0‖ ≤ R := by
  obtain ⟨rmin, rmax, vmin, -, -, hbox⟩ := box_bounds hs hlam hN (pmax := pmax) hpmin ha hb
  refine ⟨rmax + pmax * (rmax * U / pmin) + pmax, fun k w hk hw hp he hu => ?_⟩
  obtain ⟨-, h2, -⟩ := hbox k.1 k.2.1 hp he
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  have hτ := abs_pairTau_le hs hpmin hp.1 hr.le h2 hu
  have hpm : 0 ≤ pmax := hk.1.le.trans hp.2
  have hy := norm_y_le hs hlam hN hk hw 0
  have hv := norm_v_le hs hlam hN hk hw 0
  rw [zero_sub, abs_neg] at hy
  have hT : 0 ≤ rmax * U / pmin := (abs_nonneg _).trans hτ
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · calc ‖(w 0 0).1‖ ≤ _ := hy
      _ ≤ rmax + pmax * (rmax * U / pmin) := add_le_add h2 (mul_le_mul hp.2 hτ (abs_nonneg _) hpm)
      _ ≤ _ := le_add_of_nonneg_right hpm
  · have : 0 ≤ rmax + pmax * (rmax * U / pmin) := add_nonneg (hr.le.trans h2) (by positivity)
    linarith [hp.2]

end KineticRiesz.Impl.LaneD.PairInverse
