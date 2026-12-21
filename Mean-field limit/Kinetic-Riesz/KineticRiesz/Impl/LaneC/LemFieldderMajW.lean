module

public import KineticRiesz.Impl.LaneC.LemFieldderMajCore

/-!
# lem:fieldder majorant: bounds at a fixed time `w` (l.2198-2212)

With `Q` the velocity column of the flow (`‖fst Q‖ ≤ C_q σ`, `‖snd Q‖ ≤ L_j`), the pointwise
majorant `σ|∇ₓK♮| + |∇ᵥK♮| + H|K♮| ≤ C_pt g'_σ`, and the `g`-clause of eq:J with `∫ g f_w ≤ C_J H`:
* source derivative: `‖D_v L♮(a, Ψ v)‖ ≤ (C_q + L_j) C_pt g'_σ(a, c)`;
* target derivative: `‖D_v L♮(Ψ v, c)‖ ≤ (C_q + L_j) C_pt g'_σ(a, c) + C_J² (C_q + L_j) H`
  (the second term is the derivative of the subtracted mean, "add `CH²` for centering");
* value: `H ‖L♮(a, c)‖ ≤ C_pt g'_σ(a, c) + C_J² H`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- Column algebra: `X‖fst Q‖ + V‖snd Q‖ ≤ (C_q + L_j) G` from `σX + V + k ≤ G`. -/
theorem col_alg {X V k G fQ sQ Cq Lj σ : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V) (hk : 0 ≤ k)
    (hCq : 0 ≤ Cq) (hLj : 0 ≤ Lj) (hσ : 0 ≤ σ) (h1 : fQ ≤ Cq * σ) (h2 : sQ ≤ Lj)
    (hG : σ * X + V + k ≤ G) : X * fQ + V * sQ ≤ (Cq + Lj) * G := by
  have e1 := mul_le_mul_of_nonneg_left h1 hX
  have e2 := mul_le_mul_of_nonneg_left h2 hV
  have e3 : (Cq + Lj) * (σ * X + V) ≤ (Cq + Lj) * G :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_nonneg hLj (mul_nonneg hσ hX), mul_nonneg hCq hV]

/-- Source direction at a fixed time. -/
theorem perw_src {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α σ : ℝ}
    (hJ : Differentiable ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2))
    (g : Phase d → ℝ) (a : Phase d) {Ψ : Pos d → Phase d} {Q : Pos d →L[ℝ] Phase d} {v₀ : Pos d}
    (hΨ : HasFDerivAt Ψ Q v₀) {Cq Lj Cpt : ℝ} (hCq : 0 ≤ Cq) (hLj : 0 ≤ Lj) (hσ : 0 ≤ σ)
    (hc1 : ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q‖ ≤ Cq * σ)
    (hc2 : ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q‖ ≤ Lj)
    (hpt : σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) (Ψ v₀)) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) (Ψ v₀)) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α a (Ψ v₀)‖ ≤ Cpt * gPrime N δ H α M r₀ σ a (Ψ v₀))
    (hH : 0 ≤ H) :
    ‖fderiv ℝ (fun v => Lsharp K χ r₀ M N δ H α g a (Ψ v)) v₀‖ ≤
      (Cq + Lj) * (Cpt * gPrime N δ H α M r₀ σ a (Ψ v₀)) :=
  (Lsharp_src_fderiv_le hJ g a hΨ).trans (col_alg (norm_nonneg _) (norm_nonneg _)
    (mul_nonneg hH (norm_nonneg _)) hCq hLj hσ hc1 hc2 hpt)

/-- The mean at `a` against `g`, in the form consumed below. -/
theorem perw_mean_aux {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α CJ : ℝ} {g : Phase d → ℝ}
    (hH : 0 < H) (a : Phase d)
    (hmint : Integrable fun y => gMaj N δ H α M r₀ a y * g y)
    (hmI : ∫ y, gMaj N δ H α M r₀ a y * g y ≤ CJ * H) (c : ℝ) (hc : 0 ≤ c) :
    (Integrable fun y => g y * (c * gMaj N δ H α M r₀ a y)) ∧
      ∫ y, g y * (c * gMaj N δ H α M r₀ a y) ≤ c * (CJ * H) := by
  have e : (fun y => g y * (c * gMaj N δ H α M r₀ a y)) =
      fun y => c * (gMaj N δ H α M r₀ a y * g y) := funext fun y => by ring
  have hi : Integrable fun y => c * (gMaj N δ H α M r₀ a y * g y) := hmint.const_mul c
  have ei : ∫ y, c * (gMaj N δ H α M r₀ a y * g y) = c * ∫ y, gMaj N δ H α M r₀ a y * g y :=
    integral_const_mul _ _
  rw [e]
  exact ⟨hi, by rw [ei]; exact mul_le_mul_of_nonneg_left hmI hc⟩

/-- Target direction at a fixed time (includes the subtracted mean). -/
theorem perw_tgt (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {N δ H α σ : ℝ} {g : Phase d → ℝ} (hg : Integrable g)
    (hg0 : ∀ y, 0 ≤ g y) (c : Phase d) {Ψ : Pos d → Phase d} {Q : Pos d →L[ℝ] Phase d}
    {v₀ : Pos d} (hΨ : HasFDerivAt Ψ Q v₀) {Cq Lj Cpt CJ : ℝ} (hCq : 0 ≤ Cq) (hLj : 0 ≤ Lj)
    (hCJ : 0 ≤ CJ) (hσ : 0 ≤ σ) (hσH : σ ≤ H) (hH : 0 < H)
    (hc1 : ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q‖ ≤ Cq * σ)
    (hc2 : ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q‖ ≤ Lj)
    (hpt : σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, (Ψ v₀).2) c) (Ψ v₀).1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α ((Ψ v₀).1, v) c) (Ψ v₀).2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α (Ψ v₀) c‖ ≤ Cpt * gPrime N δ H α M r₀ σ (Ψ v₀) c)
    (hcl : ∀ y, H * ‖Ksharp K χ r₀ M N δ H α (Ψ v₀) y‖ +
        H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, (Ψ v₀).2) y) (Ψ v₀).1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α ((Ψ v₀).1, v) y) (Ψ v₀).2‖ ≤
          CJ * gMaj N δ H α M r₀ (Ψ v₀) y)
    (hmint : Integrable fun y => gMaj N δ H α M r₀ (Ψ v₀) y * g y)
    (hmI : ∫ y, gMaj N δ H α M r₀ (Ψ v₀) y * g y ≤ CJ * H) :
    ‖fderiv ℝ (fun v => Lsharp K χ r₀ M N δ H α g (Ψ v) c) v₀‖ ≤
      (Cq + Lj) * (Cpt * gPrime N δ H α M r₀ σ (Ψ v₀) c) + CJ ^ 2 * (Cq + Lj) * H := by
  have hJd : Differentiable ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).differentiable (by norm_num)
  have hG0 : 0 ≤ Cpt * gPrime N δ H α M r₀ σ (Ψ v₀) c :=
    le_trans (by positivity) hpt
  rw [(Lsharp_tgt_hasFDerivAt hd hs hK2 hKb hχ hr₀ hM N δ H α hg c hΨ).fderiv]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    have h := fderiv_inl_comp_le (hJd (Ψ v₀, c)) Q p
    have e : ((fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2)
        (Ψ v₀, c)).comp (Q.prod (0 : Pos d →L[ℝ] Phase d))) p =
        fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (Ψ v₀, c)
          (Q p, 0) := by simp
    rw [e]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact col_alg (norm_nonneg _) (norm_nonneg _) (mul_nonneg hH.le (norm_nonneg _)) hCq hLj hσ
      hc1 hc2 hpt
  · have hX : ∀ y, ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, (Ψ v₀).2) y) (Ψ v₀).1‖ ≤
        CJ / H * gMaj N δ H α M r₀ (Ψ v₀) y := by
      intro y
      rw [div_mul_eq_mul_div, le_div_iff₀ hH]
      have := hcl y
      nlinarith [mul_nonneg hH.le (norm_nonneg (Ksharp K χ r₀ M N δ H α (Ψ v₀) y)),
        norm_nonneg (fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α ((Ψ v₀).1, v) y) (Ψ v₀).2)]
    have hV : ∀ y, ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α ((Ψ v₀).1, v) y) (Ψ v₀).2‖ ≤
        CJ * gMaj N δ H α M r₀ (Ψ v₀) y := by
      intro y
      have := hcl y
      nlinarith [mul_nonneg hH.le (norm_nonneg (Ksharp K χ r₀ M N δ H α (Ψ v₀) y)),
        mul_nonneg hH.le (norm_nonneg
          (fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, (Ψ v₀).2) y) (Ψ v₀).1))]
    obtain ⟨iX, IX⟩ := perw_mean_aux (K := K) (χ := χ) hH (Ψ v₀) hmint hmI (CJ / H) (by positivity)
    obtain ⟨iV, IV⟩ := perw_mean_aux (K := K) (χ := χ) hH (Ψ v₀) hmint hmI CJ hCJ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    have h := mean_fderiv_apply_le hd hs hK2 hKb hχ hr₀ hM N δ H α hg hg0 (Ψ v₀) hX hV iX iV (Q p)
    have e : ((fderiv ℝ (fun z => ∫ y, g y • Ksharp K χ r₀ M N δ H α z y) (Ψ v₀)).comp Q) p =
        fderiv ℝ (fun z => ∫ y, g y • Ksharp K χ r₀ M N δ H α z y) (Ψ v₀) (Q p) := rfl
    rw [e]
    refine h.trans ?_
    have q1 : ‖(Q p).1‖ ≤ Cq * σ * ‖p‖ :=
      (((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
    have q2 : ‖(Q p).2‖ ≤ Lj * ‖p‖ :=
      (((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
    have IX' : (∫ y, g y * (CJ / H * gMaj N δ H α M r₀ (Ψ v₀) y)) ≤ CJ ^ 2 := by
      refine IX.trans (le_of_eq ?_); field_simp
    have IV' : (∫ y, g y * (CJ * gMaj N δ H α M r₀ (Ψ v₀) y)) ≤ CJ ^ 2 * H := by
      refine IV.trans (le_of_eq ?_); ring
    have hp := norm_nonneg p
    have j1 := mul_le_mul_of_nonneg_left IX' (norm_nonneg (Q p).1)
    have j2 := mul_le_mul_of_nonneg_left IV' (norm_nonneg (Q p).2)
    have j3 := mul_le_mul_of_nonneg_right q1 (sq_nonneg CJ)
    have j4 := mul_le_mul_of_nonneg_right q2 (mul_nonneg (sq_nonneg CJ) hH.le)
    have j5 : Cq * σ * ‖p‖ * CJ ^ 2 ≤ Cq * H * ‖p‖ * CJ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hσH hCq
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hp (sq_nonneg CJ))
      nlinarith
    nlinarith

/-- Value at a fixed time: `H‖L♮(a,c)‖ ≤ C_pt g'_σ(a,c) + C_J² H`. -/
theorem perw_val {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α σ : ℝ} {g : Phase d → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (a c : Phase d) {Cpt CJ : ℝ} (hCJ : 0 ≤ CJ) (hσ : 0 ≤ σ) (hH : 0 < H)
    (hpt : σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) c) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) c) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α a c‖ ≤ Cpt * gPrime N δ H α M r₀ σ a c)
    (hcl : ∀ y, H * ‖Ksharp K χ r₀ M N δ H α a y‖ +
        H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2‖ ≤
          CJ * gMaj N δ H α M r₀ a y)
    (hmint : Integrable fun y => gMaj N δ H α M r₀ a y * g y)
    (hmI : ∫ y, gMaj N δ H α M r₀ a y * g y ≤ CJ * H) :
    H * ‖Lsharp K χ r₀ M N δ H α g a c‖ ≤ Cpt * gPrime N δ H α M r₀ σ a c + CJ ^ 2 * H := by
  have hY : ∀ y, ‖Ksharp K χ r₀ M N δ H α a y‖ ≤ CJ / H * gMaj N δ H α M r₀ a y := by
    intro y
    rw [div_mul_eq_mul_div, le_div_iff₀ hH]
    have := hcl y
    nlinarith [mul_nonneg hH.le (norm_nonneg
        (fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1)),
      norm_nonneg (fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2)]
  obtain ⟨iY, IY⟩ := perw_mean_aux (K := K) (χ := χ) hH a hmint hmI (CJ / H) (by positivity)
  have hm := mean_norm_le (K := K) (χ := χ) (r₀ := r₀) (M := M) (N := N) (δ := δ) (H := H)
    (α := α) hg0 a hY iY
  have IY' : (∫ y, g y * (CJ / H * gMaj N δ H α M r₀ a y)) ≤ CJ ^ 2 := by
    refine IY.trans (le_of_eq ?_); field_simp
  have hL : ‖Lsharp K χ r₀ M N δ H α g a c‖ ≤ ‖Ksharp K χ r₀ M N δ H α a c‖ +
      ‖∫ y, g y • Ksharp K χ r₀ M N δ H α a y‖ := norm_sub_le _ _
  have h1 := mul_le_mul_of_nonneg_left hL hH.le
  have h2 := mul_le_mul_of_nonneg_left (hm.trans IY') hH.le
  have h3 := mul_nonneg hσ (norm_nonneg (fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) c) a.1))
  have h4 := norm_nonneg (fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) c) a.2)
  nlinarith

end KineticRiesz.Impl.LaneC.LemFieldderAux
