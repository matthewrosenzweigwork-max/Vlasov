module

public import KineticRiesz.Impl.LaneC.LemFieldderMajPt
public import KineticRiesz.Impl.LaneC.LemFieldderMajGen
public import KineticRiesz.Impl.LaneC.LemFieldderMean
public import KineticRiesz.Impl.LaneC.ShiftsWeight

/-!
# lem:fieldder majorant: derivatives of `L♮_w(z,z')` along a velocity direction (l.2198-2212)

`K♮(z,z')` depends only on `z - z'`, so its derivative in the second point is minus its derivative
in the first point. The derivative of `L♮_w(a, Ψ(v))` (source `k`) and of `L♮_w(Ψ(v), c)` (target `i`,
including the subtracted mean) along a velocity column `Q` is bounded by the partial derivatives in
the first point times the position and velocity blocks of `Q`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `K♮` is translation invariant. -/
theorem Ksharp_translate (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ)
    (a c h : Phase d) : Ksharp K χ r₀ M N δ H α (a + h) (c + h) = Ksharp K χ r₀ M N δ H α a c := by
  simp only [Ksharp, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Partial derivatives in the first point: `‖DF(a,c)(q,0)‖ ≤ ‖∂ₓ‖‖q.1‖ + ‖∂ᵥ‖‖q.2‖`. -/
theorem fderiv_inl_apply_le {F : Phase d × Phase d → Pos d} {a c : Phase d}
    (hF : DifferentiableAt ℝ F (a, c)) (q : Phase d) :
    ‖fderiv ℝ F (a, c) (q, 0)‖ ≤ ‖fderiv ℝ (fun x => F ((x, a.2), c)) a.1‖ * ‖q.1‖ +
      ‖fderiv ℝ (fun v => F ((a.1, v), c)) a.2‖ * ‖q.2‖ := by
  set Lx := (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)).comp
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) with hLx
  set Lv := (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)).comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) with hLv
  have hx : HasFDerivAt (fun x : Pos d => ((x, a.2), c)) Lx a.1 := by
    refine ((Lx.hasFDerivAt (x := a.1)).add_const (((0 : Pos d), a.2), c)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp [hLx]
  have hv : HasFDerivAt (fun v : Pos d => ((a.1, v), c)) Lv a.2 := by
    refine ((Lv.hasFDerivAt (x := a.2)).add_const ((a.1, (0 : Pos d)), c)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp [hLv]
  have ex : fderiv ℝ (fun x => F ((x, a.2), c)) a.1 = (fderiv ℝ F (a, c)).comp Lx :=
    (hF.hasFDerivAt.comp a.1 hx).fderiv
  have ev : fderiv ℝ (fun v => F ((a.1, v), c)) a.2 = (fderiv ℝ F (a, c)).comp Lv :=
    (hF.hasFDerivAt.comp a.2 hv).fderiv
  have hq : ((q, 0) : Phase d × Phase d) = Lx q.1 + Lv q.2 := by
    ext <;> simp [hLx, hLv]
  rw [hq, map_add, ex, ev]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have := ((fderiv ℝ F (a, c)).comp Lx).le_opNorm q.1
    simpa using this
  · have := ((fderiv ℝ F (a, c)).comp Lv).le_opNorm q.2
    simpa using this

/-- Translation invariance: `DJ(a,c)(0,p) = -DJ(a,c)(p,0)` for `J(q) = K♮(q.1,q.2)`. -/
theorem Ksharp_fderiv_snd {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ} {a c : Phase d}
    (hJ : DifferentiableAt ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (a, c))
    (p : Phase d) :
    fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (a, c) (0, p) =
      -fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (a, c) (p, 0) := by
  set J := fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2 with hJdef
  have hshift : HasFDerivAt (fun h : Phase d => (a, c) + (h, h))
      ((ContinuousLinearMap.id ℝ (Phase d)).prod (ContinuousLinearMap.id ℝ (Phase d))) 0 :=
    ((hasFDerivAt_id (0 : Phase d)).prodMk (hasFDerivAt_id (0 : Phase d))).const_add (a, c)
  have hJ' : HasFDerivAt J (fderiv ℝ J (a, c)) ((a, c) + ((0 : Phase d), (0 : Phase d))) := by
    have e : (a, c) + ((0 : Phase d), (0 : Phase d)) = (a, c) := by simp
    rw [e]; exact hJ.hasFDerivAt
  have hcomp := hJ'.comp (0 : Phase d) hshift
  have hconst : (J ∘ fun h : Phase d => (a, c) + (h, h)) = fun _ => J (a, c) := by
    funext h; simp only [Function.comp, hJdef, Prod.fst_add, Prod.snd_add]
    exact Ksharp_translate K χ r₀ M N δ H α a c h
  rw [hconst] at hcomp
  have h0 := hcomp.unique (hasFDerivAt_const (J (a, c)) (0 : Phase d))
  have hp := congrArg (fun L : Phase d →L[ℝ] Pos d => L p) h0
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.zero_apply] at hp
  have hsplit : ((p, p) : Phase d × Phase d) = (p, 0) + (0, p) := by ext <;> simp
  rw [hsplit, map_add] at hp
  exact eq_neg_of_add_eq_zero_right hp

/-- Block norms of a velocity column `Q`: `‖DJ(a,c)(Q p, 0)‖ ≤ (‖∂ₓ‖‖fst Q‖ + ‖∂ᵥ‖‖snd Q‖)‖p‖`. -/
theorem fderiv_inl_comp_le {F : Phase d × Phase d → Pos d} {a c : Phase d}
    (hF : DifferentiableAt ℝ F (a, c)) (Q : Pos d →L[ℝ] Phase d) (p : Pos d) :
    ‖fderiv ℝ F (a, c) (Q p, 0)‖ ≤ (‖fderiv ℝ (fun x => F ((x, a.2), c)) a.1‖ *
        ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q‖ +
      ‖fderiv ℝ (fun v => F ((a.1, v), c)) a.2‖ *
        ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q‖) * ‖p‖ := by
  refine (fderiv_inl_apply_le hF (Q p)).trans ?_
  have h1 : ‖(Q p).1‖ ≤ ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q‖ * ‖p‖ :=
    ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q).le_opNorm p
  have h2 : ‖(Q p).2‖ ≤ ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q‖ * ‖p‖ :=
    ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q).le_opNorm p
  have := norm_nonneg (fderiv ℝ (fun x => F ((x, a.2), c)) a.1)
  have := norm_nonneg (fderiv ℝ (fun v => F ((a.1, v), c)) a.2)
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (fderiv ℝ (fun x => F ((x, a.2), c)) a.1)),
    mul_le_mul_of_nonneg_left h2 (norm_nonneg (fderiv ℝ (fun v => F ((a.1, v), c)) a.2))]

/-- Source direction: `‖D_v L♮(a, Ψ v)‖ ≤ ‖∂ₓK♮(a,c)‖‖fst Q‖ + ‖∂ᵥK♮(a,c)‖‖snd Q‖`, `Q = DΨ`. -/
theorem Lsharp_src_fderiv_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ}
    (hJ : Differentiable ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2))
    (g : Phase d → ℝ) (a : Phase d) {Ψ : Pos d → Phase d} {Q : Pos d →L[ℝ] Phase d} {v₀ : Pos d}
    (hΨ : HasFDerivAt Ψ Q v₀) :
    ‖fderiv ℝ (fun v => Lsharp K χ r₀ M N δ H α g a (Ψ v)) v₀‖ ≤
      ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) (Ψ v₀)) a.1‖ *
          ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) (Ψ v₀)) a.2‖ *
          ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp Q‖ := by
  set J := fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2 with hJdef
  have hd : HasFDerivAt (fun v => Lsharp K χ r₀ M N δ H α g a (Ψ v))
      ((fderiv ℝ J (a, Ψ v₀)).comp ((0 : Pos d →L[ℝ] Phase d).prod Q)) v₀ := by
    have h := ((hJ (a, Ψ v₀)).hasFDerivAt.comp v₀ ((hasFDerivAt_const a v₀).prodMk hΨ)).sub_const
      (∫ y, g y • Ksharp K χ r₀ M N δ H α a y)
    exact h
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply]
  rw [Ksharp_fderiv_snd (hJ _), norm_neg]
  exact fderiv_inl_comp_le (hJ _) Q p

/-- The mean term: `‖D m(a)(q)‖ ≤ ‖q.1‖ ∫ g X + ‖q.2‖ ∫ g V` for majorants `X, V` of the partial
derivatives of `K♮(a, ·)`. -/
theorem mean_fderiv_apply_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {g : Phase d → ℝ} (hg : Integrable g)
    (hg0 : ∀ y, 0 ≤ g y) (a : Phase d) {X V : Phase d → ℝ}
    (hX : ∀ y, ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1‖ ≤ X y)
    (hV : ∀ y, ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2‖ ≤ V y)
    (hXi : Integrable fun y => g y * X y) (hVi : Integrable fun y => g y * V y) (q : Phase d) :
    ‖fderiv ℝ (fun z => ∫ y, g y • Ksharp K χ r₀ M N δ H α z y) a q‖ ≤
      ‖q.1‖ * (∫ y, g y * X y) + ‖q.2‖ * ∫ y, g y * V y := by
  set J := fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2 with hJdef
  have hJc : ContDiff ℝ 2 J := Ksharp_contDiff hχ hK2 hr₀ hM N δ H α
  have hJd : Differentiable ℝ J := hJc.differentiable (by norm_num)
  obtain ⟨B, hB0, hB⟩ := Ksharp_fderiv_bound hd hs hK2 hK hχ hr₀ hM N δ H α
  rw [(mean_hasFDerivAt hd hs hK2 hK hχ hr₀ hM N δ H α hg a).fderiv]
  set L : Phase d → (Phase d →L[ℝ] Pos d) := fun y =>
    (fderiv ℝ J (a, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)) with hL
  have hLc : Continuous L :=
    ((hJc.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  have hLb : ∀ y, ‖L y‖ ≤ B := fun y =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hB (a, y)).2
      (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _) hB0).trans (by rw [mul_one]))
  have hint : Integrable fun y => g y • L y := by
    refine Integrable.mono' (hg.norm.mul_const B)
      (hg.aestronglyMeasurable.smul hLc.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hLb y) (norm_nonneg _)
  have hdir : ∀ (p : Phase d) (c : ℝ) (W : Phase d → ℝ), (Integrable fun y => g y * W y) →
      (∀ y, ‖L y p‖ ≤ c * W y) → 0 ≤ c →
      ‖(∫ y, g y • L y) p‖ ≤ c * ∫ y, g y * W y := by
    intro p c W hW hpt hc
    rw [ContinuousLinearMap.integral_apply hint]
    have i1 : Integrable fun y => c * (g y * W y) := hW.const_mul _
    have eX : ∫ y, c * (g y * W y) = c * ∫ y, g y * W y := integral_const_mul _ _
    rw [← eX]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) i1 (ae_of_all _ fun y => ?_)
    show ‖(g y • L y) p‖ ≤ c * (g y * W y)
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (hg0 y)]
    calc g y * ‖L y p‖ ≤ g y * (c * W y) := mul_le_mul_of_nonneg_left (hpt y) (hg0 y)
      _ = c * (g y * W y) := by ring
  have hx : ∀ y, ‖L y (q.1, 0)‖ ≤ ‖q.1‖ * X y := by
    intro y
    have h := fderiv_inl_apply_le (hJd (a, y)) ((q.1, 0) : Phase d)
    simp only [norm_zero, mul_zero, add_zero] at h
    calc ‖L y (q.1, 0)‖ = ‖fderiv ℝ J (a, y) ((q.1, 0), 0)‖ := rfl
      _ ≤ _ := h
      _ ≤ X y * ‖q.1‖ := mul_le_mul_of_nonneg_right (hX y) (norm_nonneg _)
      _ = ‖q.1‖ * X y := by ring
  have hv : ∀ y, ‖L y (0, q.2)‖ ≤ ‖q.2‖ * V y := by
    intro y
    have h := fderiv_inl_apply_le (hJd (a, y)) ((0, q.2) : Phase d)
    simp only [norm_zero, mul_zero, zero_add] at h
    calc ‖L y (0, q.2)‖ = ‖fderiv ℝ J (a, y) ((0, q.2), 0)‖ := rfl
      _ ≤ _ := h
      _ ≤ V y * ‖q.2‖ := mul_le_mul_of_nonneg_right (hV y) (norm_nonneg _)
      _ = ‖q.2‖ * V y := by ring
  show ‖(∫ y, g y • L y) q‖ ≤ ‖q.1‖ * (∫ y, g y * X y) + ‖q.2‖ * ∫ y, g y * V y
  have e : (∫ y, g y • L y) q = (∫ y, g y • L y) (q.1, 0) + (∫ y, g y • L y) (0, q.2) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [e]
  have h1 : ‖(∫ y, g y • L y) (q.1, 0)‖ ≤ ‖q.1‖ * ∫ y, g y * X y :=
    hdir (q.1, 0) ‖q.1‖ X hXi hx (norm_nonneg _)
  have h2 : ‖(∫ y, g y • L y) (0, q.2)‖ ≤ ‖q.2‖ * ∫ y, g y * V y :=
    hdir (0, q.2) ‖q.2‖ V hVi hv (norm_nonneg _)
  have h4 : ‖(∫ y, g y • L y) (q.1, 0)‖ + ‖(∫ y, g y • L y) (0, q.2)‖ ≤
      ‖q.1‖ * (∫ y, g y * X y) + ‖q.2‖ * ∫ y, g y * V y := add_le_add h1 h2
  exact le_trans (norm_add_le _ _) h4

/-- The mean value: `‖m(a)‖ ≤ ∫ g Y` for a majorant `Y` of `|K♮(a,·)|`. -/
theorem mean_norm_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ} {g : Phase d → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (a : Phase d) {Y : Phase d → ℝ}
    (hY : ∀ y, ‖Ksharp K χ r₀ M N δ H α a y‖ ≤ Y y) (hYi : Integrable fun y => g y * Y y) :
    ‖∫ y, g y • Ksharp K χ r₀ M N δ H α a y‖ ≤ ∫ y, g y * Y y := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hYi (ae_of_all _ fun y => ?_)
  show ‖g y • Ksharp K χ r₀ M N δ H α a y‖ ≤ g y * Y y
  rw [norm_smul, Real.norm_of_nonneg (hg0 y)]
  exact mul_le_mul_of_nonneg_left (hY y) (hg0 y)

/-- Target direction: `D_v L♮(Ψ v, c) = DJ(a,c)(Q·,0) - Dm(a) Q`. -/
theorem Lsharp_tgt_hasFDerivAt (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {g : Phase d → ℝ} (hg : Integrable g)
    (c : Phase d) {Ψ : Pos d → Phase d} {Q : Pos d →L[ℝ] Phase d} {v₀ : Pos d}
    (hΨ : HasFDerivAt Ψ Q v₀) :
    HasFDerivAt (fun v => Lsharp K χ r₀ M N δ H α g (Ψ v) c)
      ((fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (Ψ v₀, c)).comp
          (Q.prod (0 : Pos d →L[ℝ] Phase d)) -
        (fderiv ℝ (fun z => ∫ y, g y • Ksharp K χ r₀ M N δ H α z y) (Ψ v₀)).comp Q) v₀ := by
  have hJd : Differentiable ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).differentiable (by norm_num)
  have h1 := (hJd (Ψ v₀, c)).hasFDerivAt.comp v₀ (hΨ.prodMk (hasFDerivAt_const c v₀))
  exact h1.sub ((mean_hasFDerivAt hd hs hK2 hK hχ hr₀ hM N δ H α hg (Ψ v₀)).differentiableAt.hasFDerivAt.comp v₀ hΨ)

/-- `gPrime` is jointly continuous in `(σ, z, z')`. -/
theorem continuous_gPrime {N δ H α M r₀ : ℝ} (hM : 0 < M) :
    Continuous fun q : ℝ × Phase d × Phase d => gPrime N δ H α M r₀ q.1 q.2.1 q.2.2 := by
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  have e : (fun q : ℝ × Phase d × Phase d => gPrime N δ H α M r₀ q.1 q.2.1 q.2.2) = fun q =>
      H + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (q.2.1.1 - q.2.2.1) *
        ((q.1 * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (q.2.1.2 - q.2.2.2) +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (q.2.1.2 - q.2.2.2)) :=
    funext fun q => gPrime_eq_sum N δ H α r₀ q.1 hn q.2.1 q.2.2
  rw [e]
  refine continuous_const.add (continuous_finsetSum _ fun m _ => ?_)
  have hx : Continuous fun q : ℝ × Phase d × Phase d => q.2.1.1 - q.2.2.1 := by fun_prop
  have hv : Continuous fun q : ℝ × Phase d × Phase d => q.2.1.2 - q.2.2.2 := by fun_prop
  exact ((continuous_posMaj _).comp hx).mul
    (((continuous_fst.mul continuous_const).add continuous_const).mul
      ((continuous_fastMaj _).comp hv) |>.add
      (continuous_const.mul ((continuous_bandMaj _).comp hv)))

end KineticRiesz.Impl.LaneC.LemFieldderAux
