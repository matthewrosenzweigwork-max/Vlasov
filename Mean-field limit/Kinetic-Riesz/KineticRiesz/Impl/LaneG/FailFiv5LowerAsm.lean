module

public import KineticRiesz.Impl.LaneG.FailFiv5LowerE1
public import KineticRiesz.Impl.LaneG.FailFiv5LowerVar
public import KineticRiesz.Impl.LaneG.FailFiv5LowerAbs
public import KineticRiesz.Impl.LaneG.FailFiv5SchurSign
public import KineticRiesz.Impl.LaneU.GlogMain

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] piece L6: the assembly `ChartLowerAsmP` (lane F)

CHART_LOWER_SPLIT 16527d73, piece L6 (route PRD-77, Λ = Dy·DW⁻¹ at the isolated `W`). Plan: notes/L6_PLAN.txt.
* `chart_lower_core`: abstract elimination at one chart point: from the E1 comparison of `D fiv5Out` with the isolated
  readout, the `A_iso` lower bound, the vanishing of the observed isolated block in the `C_l` directions, the pair-0
  isolated readouts `Dy`, `DW`, the differentiated relative comparison, eq:Glog and the tide asymptotics, a lower bound
  `‖ζ‖ ≤ schurConst … (2 + 2h) ‖D fiv5Out ζ‖` (L1 `exists_leftInv_of_lower`, (e) `schur_tide_lower_sign`);
* `chartLower_of_tide_core`: `ChartE1GenP → IsoALowerP → ChartRelVarP → ChartTideP → ChartLowerP`
  (GlogP is discharged by lane U's `glogP_holds`; L2 `chart_var_flow_gen` and L3a `isoVarFormula_holds` are used directly);
* `chartLower_of_tide_of_premises`, `chartLowerAsm_of_premises`: the same with L4 discharged by `chart_e1_gen_of_ode`;
  the remaining explicit premises are L3b `IsoVarOdeP`, L3c `IsoALowerP` (lane W) and L5 `ChartRelVarP` (lane U),
  to be discharged by a one-line `chartLowerAsm_holds` once they are staged.
Author F; reviewer R.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped RealInnerProductSpace

section Blocks

variable (d k : ℕ)

/-- The velocity half difference `Y'`. -/
def lowVProj : Fiv5Out d k →L[ℝ] Pos d :=
  (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    ((ContinuousLinearMap.snd ℝ (Fin (k - 2) → Pos d × Pos d) (Pos d × Pos d)).comp
      (ContinuousLinearMap.snd ℝ (Pos d × Pos d) ((Fin (k - 2) → Pos d × Pos d) × Pos d × Pos d)))

theorem lowVProj_apply (o : Fiv5Out d k) : lowVProj d k o = o.2.2.1 := rfl

/-- The position half difference `Y`. -/
def lowYProj : Fiv5Out d k →L[ℝ] Pos d :=
  (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
    ((ContinuousLinearMap.snd ℝ (Fin (k - 2) → Pos d × Pos d) (Pos d × Pos d)).comp
      (ContinuousLinearMap.snd ℝ (Pos d × Pos d) ((Fin (k - 2) → Pos d × Pos d) × Pos d × Pos d)))

theorem lowYProj_apply (o : Fiv5Out d k) : lowYProj d k o = o.2.2.2 := rfl

/-- Observed block of the output: centre phase of pair `0`, singles, `Y'`. -/
def lowXProj : Fiv5Out d k →L[ℝ] (Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d :=
  (ContinuousLinearMap.fst ℝ (Pos d × Pos d) ((Fin (k - 2) → Pos d × Pos d) × Pos d × Pos d)).prod
    (((ContinuousLinearMap.fst ℝ (Fin (k - 2) → Pos d × Pos d) (Pos d × Pos d)).comp
      (ContinuousLinearMap.snd ℝ (Pos d × Pos d) ((Fin (k - 2) → Pos d × Pos d) × Pos d × Pos d))).prod
      (lowVProj d k))

theorem lowXProj_apply (o : Fiv5Out d k) : lowXProj d k o = (o.1, o.2.1, o.2.2.1) := rfl

/-- Directions `u = (C_j, P_j)_j, w` (with `C_l` fixed). -/
def lowIncU : ((Fin (k - 1) → Pos d × Pos d) × Pos d) →L[ℝ] Fiv5In d k :=
  (ContinuousLinearMap.fst ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d)).prod
    ((ContinuousLinearMap.snd ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d)).prod 0)

theorem lowIncU_apply (u : (Fin (k - 1) → Pos d × Pos d) × Pos d) : lowIncU d k u = (u.1, u.2, 0) := rfl

/-- The direction `C_l`. -/
def lowIncE : Pos d →L[ℝ] Fiv5In d k :=
  (ContinuousLinearMap.inr ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)).comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

theorem lowIncE_apply (ξ : Pos d) : lowIncE d k ξ = (0, 0, ξ) := rfl

theorem norm_lowXProj_le (o : Fiv5Out d k) : ‖lowXProj d k o‖ ≤ ‖o‖ := by
  rw [lowXProj_apply, norm_prod_le_iff]
  refine ⟨norm_fst_le o, ?_⟩
  rw [norm_prod_le_iff]
  exact ⟨(norm_fst_le o.2).trans (norm_snd_le o),
    ((norm_fst_le o.2.2).trans (norm_snd_le o.2)).trans (norm_snd_le o)⟩

theorem norm_Y_le (o : Fiv5Out d k) : ‖o.2.2.2‖ ≤ ‖o‖ :=
  ((norm_snd_le o.2.2).trans (norm_snd_le o.2)).trans (norm_snd_le o)

theorem norm_V_le (o : Fiv5Out d k) : ‖o.2.2.1‖ ≤ ‖o‖ :=
  ((norm_fst_le o.2.2).trans (norm_snd_le o.2)).trans (norm_snd_le o)

theorem norm_lowIncU (u : (Fin (k - 1) → Pos d × Pos d) × Pos d) : ‖lowIncU d k u‖ = ‖u‖ := by
  simp only [lowIncU_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u.2)]

theorem norm_lowIncE (ξ : Pos d) : ‖lowIncE d k ξ‖ = ‖ξ‖ := by
  simp only [lowIncE_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg ξ)]

theorem norm_le_lowSplit (ζ : Fiv5In d k) :
    ‖ζ‖ ≤ ‖((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d)‖ + ‖ζ.2.2‖ := by
  simp only [Prod.norm_def]
  have h1 := norm_nonneg ζ.1
  have h2 := norm_nonneg ζ.2.1
  have h3 := norm_nonneg ζ.2.2
  have h4 := le_max_left ‖ζ.1‖ ‖ζ.2.1‖
  have h5 := le_max_right ‖ζ.1‖ ‖ζ.2.1‖
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

theorem finrank_lowU_X (hk : 2 ≤ k) :
    Module.finrank ℝ ((Fin (k - 1) → Pos d × Pos d) × Pos d) =
      Module.finrank ℝ ((Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin,
    Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  ring

end Blocks

variable {d : ℕ}

theorem norm_fiv5Read_le {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (pat : Fin (k - 2) → Fin 2)
    (V : Config d (2 * n)) : ‖fiv5ReadCLM hkn hk pat V‖ ≤ ‖V‖ := by
  rw [fiv5ReadCLM_apply]
  have h1 : ∀ j, ‖(V j).1‖ ≤ ‖V‖ := fun j => (norm_fst_le _).trans (norm_le_pi_norm V j)
  have h2 : ∀ j, ‖(V j).2‖ ≤ ‖V‖ := fun j => (norm_snd_le _).trans (norm_le_pi_norm V j)
  have hadd : ∀ a b : Pos d, ‖a‖ ≤ ‖V‖ → ‖b‖ ≤ ‖V‖ → ‖(1 / 2 : ℝ) • (a + b)‖ ≤ ‖V‖ := by
    intro a b ha hb
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le a b
    linarith
  have hsub : ∀ a b : Pos d, ‖a‖ ≤ ‖V‖ → ‖b‖ ≤ ‖V‖ → ‖(1 / 2 : ℝ) • (a - b)‖ ≤ ‖V‖ := by
    intro a b ha hb
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_sub_le a b
    linarith
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hadd _ _ (h1 _) (h1 _), hadd _ _ (h2 _) (h2 _)⟩,
    norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨hsub _ _ (h2 _) (h2 _), hsub _ _ (h1 _) (h1 _)⟩⟩⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun j => norm_le_pi_norm V _

theorem config_norm_le_of {N : ℕ} (V : Config d N) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, ‖(V j).1‖ ≤ r ∧ ‖(V j).2‖ ≤ r) : ‖V‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun j => norm_prod_le_iff.2 (h j)

theorem schurConst_mono {a a' b b' r r' τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hτ : 0 < τ)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : r ≤ r') : schurConst a b r τ ≤ schurConst a' b' r' τ := by
  unfold schurConst
  have hab : a * b ≤ a' * b' := mul_le_mul h1 h2 hb (ha.trans h1)
  have hra : r * a ≤ r' * a' := mul_le_mul h3 h1 ha (hr.trans h3)
  have hp : (1 + a * b) * (1 + r * a) ≤ (1 + a' * b') * (1 + r' * a') :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg zero_le_one (mul_nonneg hr ha))
      (le_trans (add_nonneg zero_le_one (mul_nonneg ha hb)) (by linarith))
  have := (div_le_div_iff_of_pos_right hτ).2 hp
  linarith

/-- An operator within `ε ≤ 1/2` of the identity is bounded below by `1/2`. -/
theorem half_lower_of_near_id (DW : Pos d →L[ℝ] Pos d) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hDW : ‖DW - ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε) (ξ : Pos d) : (1 / 2 : ℝ) * ‖ξ‖ ≤ ‖DW ξ‖ := by
  have h1 : ‖(DW - ContinuousLinearMap.id ℝ (Pos d)) ξ‖ ≤ ε * ‖ξ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDW (norm_nonneg _))
  have h2 : ξ = DW ξ - (DW - ContinuousLinearMap.id ℝ (Pos d)) ξ := by
    simp
  have h3 : ‖ξ‖ ≤ ‖DW ξ‖ + ε * ‖ξ‖ := by
    calc ‖ξ‖ = ‖DW ξ - (DW - ContinuousLinearMap.id ℝ (Pos d)) ξ‖ := by rw [← h2]
      _ ≤ ‖DW ξ‖ + ‖(DW - ContinuousLinearMap.id ℝ (Pos d)) ξ‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  nlinarith [norm_nonneg ξ]

/-- **Abstract elimination at one chart point** (L6 core). `M` = `D fiv5Out z`, `I` = the isolated readout. -/
theorem chart_lower_core {k : ℕ} (hk : 2 ≤ k) (M I : Fiv5In d k →L[ℝ] Fiv5Out d k) (Dy DW : Pos d →L[ℝ] Pos d)
    {η r₁ r₂ ε e₁ e₂ σ h c δ ρ : ℝ} {D w : Pos d}
    (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    (hE : ∀ ζ, ‖M ζ - I ζ‖ ≤ η * ‖ζ‖)
    (hA : ∀ ζ : Fiv5In d k, ζ.2.2 = 0 → ‖ζ‖ ≤ 4 * ‖lowXProj d k (I ζ)‖)
    (hB1 : ∀ ξ : Pos d, (I (lowIncE d k ξ)).1 = 0) (hB2 : ∀ ξ : Pos d, (I (lowIncE d k ξ)).2.1 = 0)
    (hY : ∀ ζ, (I ζ).2.2.2 = Dy ζ.2.1) (hV : ∀ ζ, (I ζ).2.2.1 = DW ζ.2.1)
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hr₁ : ∀ ζ, ‖(M ζ - I ζ).2.2.2‖ ≤ r₁ * ‖ζ‖) (hr₂ : ∀ ζ, ‖(M ζ - I ζ).2.2.1‖ ≤ r₂ * ‖ζ‖)
    (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hDW : ‖DW - ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε) (hDy : ‖Dy - (σ * h) • DW‖ ≤ ε * h)
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hh : 0 < h) (hδ : 0 < δ) (hD : δ < ‖D‖) (hDρ : ‖D‖ ≤ ρ)
    (hDw : δ < |⟪D, w⟫|) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hP : ∀ ξ, ‖(M (lowIncE d k ξ)).2.2.2 + ((σ * h) ^ 3 / 3) • (c • tideVec D w ξ)‖ ≤ e₁ * ‖ξ‖)
    (hQ : ∀ ξ, ‖(M (lowIncE d k ξ)).2.2.1 + (σ * h) ^ 2 • (c • tideVec D w ξ)‖ ≤ e₂ * ‖ξ‖)
    (hsmall : e₁ + 2 * h * e₂ + h ^ 3 * (2 * ε) * ‖c • tideCLM D w‖ + (r₁ + 2 * h * r₂) * 8 * η ≤
      2 / 3 * h ^ 3 * c * δ / ρ ^ 4) (ζ : Fiv5In d k) :
    ‖ζ‖ ≤ schurConst 8 η (r₁ + 2 * h * r₂) (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) * (2 + 2 * h) * ‖M ζ‖ := by
  -- the inverse of `DW`
  obtain ⟨DWi, hDWi, hDWin⟩ :=
    exists_leftInv_of_lower DW (by norm_num : (0 : ℝ) < 1 / 2) (half_lower_of_near_id DW hε2 hDW) rfl
  have hDWin' : ‖DWi‖ ≤ 2 := by
    have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [e] at hDWin
    exact hDWin
  have hsurj : Function.Surjective DW := by
    have hinj : Function.Injective (DW : Pos d →ₗ[ℝ] Pos d) := fun a b hab =>
      calc a = DWi (DW a) := (hDWi a).symm
        _ = DWi (DW b) := congrArg DWi hab
        _ = b := hDWi b
    exact LinearMap.injective_iff_surjective.mp hinj
  set Λ : Pos d →L[ℝ] Pos d := Dy.comp DWi with hΛ
  have hΛDW : ∀ ξ, Λ (DW ξ) = Dy ξ := fun ξ => by
    rw [hΛ, ContinuousLinearMap.comp_apply, hDWi]
  have hG : ‖Λ - (σ * h) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ h * (2 * ε) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hh.le (by linarith)) fun y => ?_
    obtain ⟨ξ, rfl⟩ := hsurj y
    have e1 : (Λ - (σ * h) • ContinuousLinearMap.id ℝ (Pos d)) (DW ξ) = (Dy - (σ * h) • DW) ξ := by
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        hΛDW]
    have e2 : ‖ξ‖ ≤ 2 * ‖DW ξ‖ := by
      calc ‖ξ‖ = ‖DWi (DW ξ)‖ := by rw [hDWi]
        _ ≤ ‖DWi‖ * ‖DW ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * ‖DW ξ‖ := mul_le_mul_of_nonneg_right hDWin' (norm_nonneg _)
    rw [e1]
    calc ‖(Dy - (σ * h) • DW) ξ‖ ≤ ‖Dy - (σ * h) • DW‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * h) * (2 * ‖DW ξ‖) := mul_le_mul hDy e2 (norm_nonneg _) (mul_nonneg hε hh.le)
      _ = h * (2 * ε) * ‖DW ξ‖ := by ring
  have hσabs : |σ * h| = h := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hh]
    · rw [neg_one_mul, abs_neg, abs_of_pos hh]
  have hΛn : ‖Λ‖ ≤ 2 * h := by
    have h1 : ‖(σ * h) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, hσabs]
      calc h * ‖ContinuousLinearMap.id ℝ (Pos d)‖ ≤ h * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hh.le
        _ = h := mul_one h
    have h2 : ‖Λ‖ ≤ ‖Λ - (σ * h) • ContinuousLinearMap.id ℝ (Pos d)‖ +
        ‖(σ * h) • ContinuousLinearMap.id ℝ (Pos d)‖ := by
      calc ‖Λ‖ = ‖(Λ - (σ * h) • ContinuousLinearMap.id ℝ (Pos d)) +
            (σ * h) • ContinuousLinearMap.id ℝ (Pos d)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : h * (2 * ε) ≤ h := by
      have := mul_le_mul_of_nonneg_left (show 2 * ε ≤ 1 by linarith) hh.le
      linarith
    linarith
  -- blocks
  set A : ((Fin (k - 1) → Pos d × Pos d) × Pos d) →L[ℝ]
      ((Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d) :=
    (lowXProj d k).comp (M.comp (lowIncU d k)) with hAdef
  set B : Pos d →L[ℝ] ((Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d) :=
    (lowXProj d k).comp (M.comp (lowIncE d k)) with hBdef
  set R : ((Fin (k - 1) → Pos d × Pos d) × Pos d) →L[ℝ] Pos d :=
    (lowYProj d k).comp (M.comp (lowIncU d k)) - Λ.comp ((lowVProj d k).comp (M.comp (lowIncU d k)))
    with hRdef
  set P : Pos d →L[ℝ] Pos d := (lowYProj d k).comp (M.comp (lowIncE d k)) with hPdef
  set Q : Pos d →L[ℝ] Pos d := (lowVProj d k).comp (M.comp (lowIncE d k)) with hQdef
  have hXd : ∀ ζ, ‖lowXProj d k (M ζ) - lowXProj d k (I ζ)‖ ≤ η * ‖ζ‖ := fun ζ => by
    rw [← map_sub]
    exact (norm_lowXProj_le d k _).trans (hE ζ)
  have hAlow : ∀ u, (1 / 8 : ℝ) * ‖u‖ ≤ ‖A u‖ := by
    intro u
    have h1 := hA (lowIncU d k u) rfl
    rw [norm_lowIncU] at h1
    have h2 := hXd (lowIncU d k u)
    rw [norm_lowIncU] at h2
    have h3 := norm_sub_norm_le (lowXProj d k (I (lowIncU d k u))) (lowXProj d k (M (lowIncU d k u)))
    rw [norm_sub_rev] at h3
    have h4 : ‖A u‖ = ‖lowXProj d k (M (lowIncU d k u))‖ := rfl
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right hη8 (norm_nonneg u)
    linarith
  obtain ⟨Ainv, hleft, hAinv⟩ :=
    exists_leftInv_of_lower A (by norm_num : (0 : ℝ) < 1 / 8) hAlow (finrank_lowU_X d k hk)
  have hAinv' : ‖Ainv‖ ≤ 8 := by
    have e : ((1 : ℝ) / 8)⁻¹ = 8 := by norm_num
    rw [e] at hAinv
    exact hAinv
  have hBn : ‖B‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun ξ => ?_
    have h1 := hXd (lowIncE d k ξ)
    rw [norm_lowIncE] at h1
    have h0 : lowXProj d k (I (lowIncE d k ξ)) = 0 := by
      rw [lowXProj_apply, hB1, hB2, hV]
      simp [lowIncE_apply]
    rw [h0, sub_zero] at h1
    exact h1
  have hRn : ‖R‖ ≤ r₁ + 2 * h * r₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hr₁0 (mul_nonneg (by linarith) hr₂0))
      fun u => ?_
    have hz : ‖lowIncU d k u‖ = ‖u‖ := norm_lowIncU d k u
    have h0 : (I (lowIncU d k u)).2.2.2 - Λ ((I (lowIncU d k u)).2.2.1) = 0 := by
      rw [hY, hV, hΛDW, sub_self]
    have e : R u = (M (lowIncU d k u) - I (lowIncU d k u)).2.2.2 -
        Λ ((M (lowIncU d k u) - I (lowIncU d k u)).2.2.1) := by
      have e1 : R u = (M (lowIncU d k u)).2.2.2 - Λ ((M (lowIncU d k u)).2.2.1) := rfl
      have e2 : (M (lowIncU d k u)).2.2.2 - Λ ((M (lowIncU d k u)).2.2.1) =
          ((M (lowIncU d k u)).2.2.2 - (I (lowIncU d k u)).2.2.2 -
            (Λ ((M (lowIncU d k u)).2.2.1) - Λ ((I (lowIncU d k u)).2.2.1))) +
          ((I (lowIncU d k u)).2.2.2 - Λ ((I (lowIncU d k u)).2.2.1)) := by abel
      rw [e1, e2, h0, add_zero]
      simp only [Prod.snd_sub, Prod.fst_sub, map_sub]
    rw [e]
    calc ‖(M (lowIncU d k u) - I (lowIncU d k u)).2.2.2 - Λ ((M (lowIncU d k u) - I (lowIncU d k u)).2.2.1)‖
        ≤ ‖(M (lowIncU d k u) - I (lowIncU d k u)).2.2.2‖ +
          ‖Λ‖ * ‖(M (lowIncU d k u) - I (lowIncU d k u)).2.2.1‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ r₁ * ‖lowIncU d k u‖ + (2 * h) * (r₂ * ‖lowIncU d k u‖) :=
          add_le_add (hr₁ _) (mul_le_mul hΛn (hr₂ _) (norm_nonneg _) (by linarith))
      _ = (r₁ + 2 * h * r₂) * ‖u‖ := by rw [hz]; ring
  have hPn : ‖P + ((σ * h) ^ 3 / 3) • (c • tideCLM D w)‖ ≤ e₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ he₁ fun ξ => ?_
    have e : (P + ((σ * h) ^ 3 / 3) • (c • tideCLM D w)) ξ =
        (M (lowIncE d k ξ)).2.2.2 + ((σ * h) ^ 3 / 3) • (c • tideVec D w ξ) := by
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        tideCLM_apply]
      rfl
    rw [e]
    exact hP ξ
  have hQn : ‖Q + (σ * h) ^ 2 • (c • tideCLM D w)‖ ≤ e₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ he₂ fun ξ => ?_
    have e : (Q + (σ * h) ^ 2 • (c • tideCLM D w)) ξ =
        (M (lowIncE d k ξ)).2.2.1 + (σ * h) ^ 2 • (c • tideVec D w ξ) := by
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        tideCLM_apply]
      rfl
    rw [e]
    exact hQ ξ
  have hsm : e₁ + ‖Λ‖ * e₂ + h ^ 3 * (2 * ε) * ‖c • tideCLM D w‖ + ‖R‖ * ‖Ainv‖ * ‖B‖ ≤
      2 / 3 * h ^ 3 * c * δ / ρ ^ 4 := by
    have h1 : ‖Λ‖ * e₂ ≤ 2 * h * e₂ := mul_le_mul_of_nonneg_right hΛn he₂
    have h2 : ‖R‖ * ‖Ainv‖ * ‖B‖ ≤ (r₁ + 2 * h * r₂) * 8 * η :=
      mul_le_mul (mul_le_mul hRn hAinv' (norm_nonneg _) (add_nonneg hr₁0 (mul_nonneg (by linarith) hr₂0)))
        hBn (norm_nonneg _) (mul_nonneg (add_nonneg hr₁0 (mul_nonneg (by linarith) hr₂0)) (by norm_num))
    linarith
  have key := schur_tide_lower_sign A B R Ainv hleft P Q Λ hσ hc hh hδ hD hDρ hDw hPn hQn hG hsm
    ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) ζ.2.2
  have hρ : 0 < ρ := by linarith
  have hτ : 0 < 2 / 3 * h ^ 3 * c * δ / ρ ^ 4 := by positivity
  have hS := schurConst_mono (norm_nonneg Ainv) (norm_nonneg B) (norm_nonneg R) hτ hAinv' hBn hRn
  have hS0 := schurConst_nonneg (norm_nonneg Ainv) (norm_nonneg B) (norm_nonneg R) hτ
  have hsplit : lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) + lowIncE d k ζ.2.2 = ζ := by
    rw [lowIncU_apply, lowIncE_apply]
    simp
  have hsum1 : A ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) + B ζ.2.2 = lowXProj d k (M ζ) := by
    calc A ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) + B ζ.2.2 =
          lowXProj d k (M (lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d))) +
            lowXProj d k (M (lowIncE d k ζ.2.2)) := rfl
      _ = lowXProj d k (M (lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) +
            lowIncE d k ζ.2.2)) := by rw [map_add M, map_add (lowXProj d k)]
      _ = lowXProj d k (M ζ) := by rw [hsplit]
  have hsum2 : R ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) + (P - Λ.comp Q) ζ.2.2 =
      (M ζ).2.2.2 - Λ ((M ζ).2.2.1) := by
    have hMs : M ζ = M (lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d)) +
        M (lowIncE d k ζ.2.2) := by rw [← map_add, hsplit]
    have e1 : R ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d) + (P - Λ.comp Q) ζ.2.2 =
        ((M (lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d))).2.2.2 -
          Λ ((M (lowIncU d k ((ζ.1, ζ.2.1) : (Fin (k - 1) → Pos d × Pos d) × Pos d))).2.2.1)) +
        ((M (lowIncE d k ζ.2.2)).2.2.2 - Λ ((M (lowIncE d k ζ.2.2)).2.2.1)) := rfl
    rw [e1, hMs]
    simp only [Prod.snd_add, Prod.fst_add, map_add]
    abel
  rw [hsum1, hsum2] at key
  have hX := norm_lowXProj_le d k (M ζ)
  have hYn : ‖(M ζ).2.2.2 - Λ ((M ζ).2.2.1)‖ ≤ (1 + 2 * h) * ‖M ζ‖ := by
    have h1 := norm_Y_le d k (M ζ)
    have h2 : ‖Λ ((M ζ).2.2.1)‖ ≤ 2 * h * ‖M ζ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hΛn (norm_V_le d k (M ζ)) (norm_nonneg _) (by linarith))
    have h3 := norm_sub_le ((M ζ).2.2.2) (Λ ((M ζ).2.2.1))
    linarith
  have hζ := norm_le_lowSplit d k ζ
  calc ‖ζ‖ ≤ schurConst ‖Ainv‖ ‖B‖ ‖R‖ (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) *
        (‖lowXProj d k (M ζ)‖ + ‖(M ζ).2.2.2 - Λ ((M ζ).2.2.1)‖) := hζ.trans key
    _ ≤ schurConst ‖Ainv‖ ‖B‖ ‖R‖ (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) * ((2 + 2 * h) * ‖M ζ‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hS0
    _ ≤ schurConst 8 η (r₁ + 2 * h * r₂) (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) * ((2 + 2 * h) * ‖M ζ‖) :=
        mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (norm_nonneg _))
    _ = _ := by ring

/-- Chain rule through a continuous linear map (generic carriers). -/
theorem fderiv_clm_comp_apply' {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : H →L[ℝ] G) {f : E → H} {z : E} (hf : DifferentiableAt ℝ f z) (ν : E) :
    fderiv ℝ (fun z' => L (f z')) z ν = L (fderiv ℝ f z ν) := by
  have hc : HasFDerivAt (fun z' => L (f z')) (L.comp (fderiv ℝ f z)) z := L.hasFDerivAt.comp z hf.hasFDerivAt
  rw [hc.fderiv]
  rfl

theorem fderiv_lowY_apply {k : ℕ} (f : Fiv5In d k → Fiv5Out d k) (z : Fiv5In d k) (hf : DifferentiableAt ℝ f z)
    (ζ : Fiv5In d k) : fderiv ℝ (fun z' : Fiv5In d k => (f z').2.2.2) z ζ = (fderiv ℝ f z ζ).2.2.2 :=
  fderiv_clm_comp_apply' (lowYProj d k) hf ζ

theorem fderiv_lowV_apply {k : ℕ} (f : Fiv5In d k → Fiv5Out d k) (z : Fiv5In d k) (hf : DifferentiableAt ℝ f z)
    (ζ : Fiv5In d k) : fderiv ℝ (fun z' : Fiv5In d k => (f z').2.2.1) z ζ = (fderiv ℝ f z ζ).2.2.1 :=
  fderiv_clm_comp_apply' (lowVProj d k) hf ζ

/-- Final constants: `S (2 + 2h) > 0` and `N^{-3002} ≤ (S (2 + 2h))⁻¹ / Cc` (pure real arithmetic). -/
theorem lower_final_arith {N h η r κ0 Cc L0 τ : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 ≤ η)
    (hη8 : η ≤ 1 / 8) (hr0 : 0 ≤ r) (hr8 : r ≤ 1 / 8) (hκ : 0 < κ0) (hCc : 0 < Cc)
    (hL0 : L0 = 4 * Cc * (8 + 4 / κ0)) (hL0N : L0 ≤ N) (hτ : τ = κ0 * (h ^ 3 / N))
    (hhN : h = N ^ (-(1000 : ℝ))) :
    0 < schurConst 8 η r τ * (2 + 2 * h) ∧
      (N ^ (3002 : ℝ))⁻¹ ≤ (schurConst 8 η r τ * (2 + 2 * h))⁻¹ / Cc := by
  have hN0 : 0 < N := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hX0 : 0 ≤ (1 + 8 * η) * (1 + r * 8) / τ := by positivity
  have hS8 : 8 ≤ schurConst 8 η r τ := by
    unfold schurConst
    linarith
  have hTpos : 0 < schurConst 8 η r τ * (2 + 2 * h) := by positivity
  refine ⟨hTpos, ?_⟩
  rw [div_eq_mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have hS4 : schurConst 8 η r τ ≤ 8 + 4 / τ := by
    have h1 : (1 + 8 * η) * (1 + r * 8) ≤ 4 := by
      have := mul_le_mul (show 1 + 8 * η ≤ 2 by linarith) (show 1 + r * 8 ≤ 2 by linarith)
        (by positivity) (by norm_num)
      linarith
    have := (div_le_div_iff_of_pos_right hτ0).2 h1
    unfold schurConst
    linarith
  have hτκ : 4 / τ = 4 / κ0 * N ^ (3001 : ℝ) := by
    have e1 : N ^ (3001 : ℝ) = N / h ^ 3 := by
      rw [eq_div_iff (by positivity), hhN, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      norm_num
    rw [e1, hτ]
    field_simp
  have hN31 : 1 ≤ N ^ (3001 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hN3002 : N ^ (3002 : ℝ) = N * N ^ (3001 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hN0.ne']
    norm_num
  rw [hτκ] at hS4
  have h2h : 2 + 2 * h ≤ 4 := by linarith
  calc schurConst 8 η r τ * (2 + 2 * h) * Cc ≤ (8 + 4 / κ0 * N ^ (3001 : ℝ)) * 4 * Cc :=
        mul_le_mul_of_nonneg_right (mul_le_mul hS4 h2h (by positivity) (by positivity)) hCc.le
    _ ≤ (8 * N ^ (3001 : ℝ) + 4 / κ0 * N ^ (3001 : ℝ)) * 4 * Cc := by
        have : (8 : ℝ) ≤ 8 * N ^ (3001 : ℝ) := by linarith
        gcongr
    _ = L0 * N ^ (3001 : ℝ) := by rw [hL0]; ring
    _ ≤ N * N ^ (3001 : ℝ) := mul_le_mul_of_nonneg_right hL0N (by positivity)
    _ = N ^ (3002 : ℝ) := hN3002.symm

/-- Eventually small negative powers of `N = 2n`. -/
theorem ev_rpow_neg_lt {c M K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, M * (((2 * n : ℕ) : ℝ)) ^ (-c) < K := by
  have h2 : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id)
  have h3 := ((tendsto_rpow_neg_atTop hc).comp h2).const_mul M
  rw [mul_zero] at h3
  exact h3.eventually (gt_mem_nhds hK)

theorem ev_ge_two_mul (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ (((2 * n : ℕ) : ℝ)) := by
  have h2 : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id)
  exact h2.eventually_ge_atTop K

/-- The smallness arithmetic of the Schur step (pure real inequality). -/
theorem lower_small_arith {N h ε lam δ ρ Bw C₁ C₂ N100 N50 T κ : ℝ} (hN : 0 < N) (hh : 0 < h)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hκ : κ = 2 / 3 * lam * δ / ρ ^ 4)
    (hT : T ≤ lam / N * (14 * Bw / δ ^ 3)) (hεK : ε * (3 + 28 * lam * Bw / δ ^ 3) ≤ κ / 2)
    (hX : 12 * C₁ * C₂ * (N100 * N50 * h * N) ≤ κ / 2) :
    ε * (h ^ 3 / N) + 2 * h * (ε * (h ^ 2 / N)) + h ^ 3 * (2 * ε) * T +
        (1 / 2 * (C₂ * N100 * h * h ^ 2) + 2 * h * (1 / 2 * (C₂ * N100 * h * h))) * 8 * (C₁ * N50 * h) ≤
      2 / 3 * h ^ 3 * (lam / N) * δ / ρ ^ 4 := by
  set q := h ^ 3 / N with hq
  have hq0 : 0 < q := by positivity
  have h3 : h ^ 3 * (2 * ε) * T ≤ q * (ε * (28 * lam * Bw / δ ^ 3)) := by
    calc h ^ 3 * (2 * ε) * T ≤ h ^ 3 * (2 * ε) * (lam / N * (14 * Bw / δ ^ 3)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = q * (ε * (28 * lam * Bw / δ ^ 3)) := by rw [hq]; field_simp; ring
  have h4 : (1 / 2 * (C₂ * N100 * h * h ^ 2) + 2 * h * (1 / 2 * (C₂ * N100 * h * h))) * 8 * (C₁ * N50 * h) =
      q * (12 * C₁ * C₂ * (N100 * N50 * h * N)) := by rw [hq]; field_simp; ring
  have h12 : ε * (h ^ 3 / N) + 2 * h * (ε * (h ^ 2 / N)) = q * (3 * ε) := by rw [hq]; field_simp; ring
  have hR : 2 / 3 * h ^ 3 * (lam / N) * δ / ρ ^ 4 = q * κ := by rw [hq, hκ]; field_simp
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hεK hX) hq0.le
  have e1 : q * (ε * (3 + 28 * lam * Bw / δ ^ 3) + 12 * C₁ * C₂ * (N100 * N50 * h * N)) =
      q * (3 * ε) + q * (ε * (28 * lam * Bw / δ ^ 3)) + q * (12 * C₁ * C₂ * (N100 * N50 * h * N)) := by ring
  have e2 : q * (κ / 2 + κ / 2) = q * κ := by ring
  rw [e1, e2] at hsum
  rw [h12, h4, hR]
  linarith

/-- **L6 core.** `ChartE1GenP → IsoALowerP → ChartRelVarP → ChartTideP → ChartLowerP`
(GlogP by lane U's `glogP_holds`). -/
theorem chartLower_of_tide_core (d : ℕ) (hE1 : ChartLowerSplit.ChartE1GenP d)
    (hAiso : ChartLowerSplit.IsoALowerP d) (hRel : ChartLowerSplit.ChartRelVarP d)
    (hT : ChartPkgSplit.ChartTideP d) : ChartPkgSplit.ChartLowerP d := by
  have hGl : ChartPkgSplit.GlogP d := KineticRiesz.Impl.LaneU.Glog.glogP_holds d
  unfold ChartLowerSplit.ChartE1GenP at hE1
  unfold ChartLowerSplit.IsoALowerP at hAiso
  unfold ChartLowerSplit.ChartRelVarP at hRel
  unfold ChartPkgSplit.ChartTideP at hT
  unfold ChartPkgSplit.GlogP at hGl
  unfold ChartPkgSplit.ChartLowerP
  intro hd lam hlam k hk K hK hdom R δa hδa
  obtain ⟨Cst, hCst, N₀, hmot⟩ := chart_motion hd hlam hK hdom R
  obtain ⟨C₁, hC₁, N₂, hE⟩ := hE1 hd lam hlam K hK hdom R Cst hCst
  obtain ⟨C₂, hC₂, N₃, hRv⟩ := hRel hd lam hlam K hK hdom R Cst C₁ hCst hC₁
  obtain ⟨Bk, hBk⟩ := hK.isBounded.exists_norm_le
  set ρ0 : ℝ := 2 * max R 1 with hρ0
  have hρ0pos : 0 < ρ0 := by
    have : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
    positivity
  set Bw : ℝ := max Bk 0 with hBw
  have hBw0 : 0 ≤ Bw := le_max_right _ _
  set κ0 : ℝ := 2 / 3 * lam * δa / ρ0 ^ 4 with hκ0
  have hκ0pos : 0 < κ0 := by positivity
  set Kε : ℝ := 3 + 28 * lam * Bw / δa ^ 3 with hKε
  have hKεpos : 0 < Kε := by positivity
  set ε : ℝ := min (1 / 2) (κ0 / (2 * Kε)) with hεdef
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεK : ε * Kε ≤ κ0 / 2 := by
    have := min_le_right (1 / 2 : ℝ) (κ0 / (2 * Kε))
    rw [← hεdef, le_div_iff₀ (by positivity)] at this
    linarith
  set Cc : ℝ := fiv5CoordConst d k hk with hCc
  have hCcpos : 0 < Cc := fiv5CoordConst_pos d k hk
  set L0 : ℝ := 4 * Cc * (8 + 4 / κ0) with hL0
  refine ⟨3002, ?_⟩
  filter_upwards [hGl hd lam hlam K hK hdom ε hεpos, hT hd lam hlam k hk K hK hdom R δa hδa ε hεpos,
    eventually_ge_atTop (max (max N₀ N₂) (max N₃ 1)),
    ev_rpow_neg_lt (c := 950) (M := C₁) (K := 1 / 8) (by norm_num) (by norm_num),
    ev_rpow_neg_lt (c := 900) (M := C₂) (K := 1 / 12) (by norm_num) (by norm_num),
    ev_rpow_neg_lt (c := 849) (M := 12 * C₁ * C₂) (K := κ0 / 2) (by norm_num) (by positivity),
    ev_ge_two_mul (max L0 1)] with n hGn hTn hn hc950 hc900 hc849 hcL
  intro hkn l hl σ hσ ρ pr pat x hx v
  have hz : fiv5InE d k hk x ∈ fiv5SIn hk l σ ρ pr K R δa := hx
  set z := fiv5InE d k hk x with hzdef
  have hn0 : 0 < n := by
    have := le_max_right N₃ 1
    have := le_max_right (max N₀ N₂) (max N₃ 1)
    omega
  have hN₀' : N₀ ≤ 2 * n := by
    have := le_max_left N₀ N₂
    have := le_max_left (max N₀ N₂) (max N₃ 1)
    omega
  have hN₂' : N₂ ≤ 2 * n := by
    have := le_max_right N₀ N₂
    have := le_max_left (max N₀ N₂) (max N₃ 1)
    omega
  have hN₃' : N₃ ≤ 2 * n := by
    have := le_max_left N₃ 1
    have := le_max_right (max N₀ N₂) (max N₃ 1)
    omega
  have hk1 : (⟨0, hn0⟩ : Fin n).val < k - 1 := by show 0 < k - 1; omega
  -- chart facts
  have hκ := hz.2.2.2.2.2.2.1
  have hb : 0 < pr.1 := (hdom _ hκ).2.2.1 rfl
  have hcap := hz.2.2.2.2.2.1
  have he1 := norm_capRef hd σ
  have hw : z.2.1 ≠ 0 := by
    intro h0
    rw [h0] at hcap
    simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg] at hcap
    linarith
  have hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 := by
    intro h0
    have h3 : ‖z.2.1‖⁻¹ • z.2.1 - capRef d σ = (-2 : ℝ) • capRef d σ := by
      rw [eq_neg_of_add_eq_zero_left h0]; module
    rw [h3, norm_smul, he1] at hcap
    norm_num at hcap
  obtain ⟨xs, hxs, -, hbd⟩ := hmot n hN₀' hn0 k hk l σ ρ pr δa z hz
  obtain ⟨hdiff, hvar⟩ := chart_var_flow_gen d lam hlam n k hkn hk l σ hσ ρ pr pat z hb hw hne xs hxs
  obtain ⟨hDW, hDy⟩ := hGn σ hσ pr hz.2.2.2.1 hz.2.2.2.2.1 z.2.1 hcap hκ
  have hiso := KineticRiesz.Impl.LaneW.isoVarFormula_holds d lam n k hn0 l σ ρ pr z hb hw hne
    (σ * stepH 1000 (2 * n))
  obtain ⟨-, hiso2, hiso3⟩ := hiso
  have hAis := hAiso lam n k hkn hk l hl σ ρ pr pat z hb hw hne (σ * stepH 1000 (2 * n))
  have hTz := hTn hkn l hl σ hσ ρ pr pat z hz
  have hEz := hE n hN₂' hn0 k hk l hl σ hσ ρ pr δa z hz xs hxs hbd
  have hRz := hRv n hN₃' hn0 k hk l hl σ hσ ρ pr δa z hz xs hxs hbd
  -- abbreviations
  set N : ℝ := (((2 * n : ℕ) : ℝ)) with hNdef
  set h : ℝ := stepH 1000 (2 * n) with hhdef
  have hN1 : 1 ≤ N := (le_max_right L0 1).trans hcL
  have hL0N : L0 ≤ N := (le_max_left L0 1).trans hcL
  have hN0 : 0 < N := by linarith
  have hhN : h = N ^ (-(1000 : ℝ)) := rfl
  have hh : 0 < h := by rw [hhN]; positivity
  have hh1 : h ≤ 1 := by rw [hhN]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hσabs : |σ * h| = h := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hh]
    · rw [neg_one_mul, abs_neg, abs_of_pos hh]
  have hσsq : (σ * h) ^ 2 = h ^ 2 := by rcases hσ with rfl | rfl <;> ring
  have hs : σ * h ∈ Icc (-h) h := by
    rcases hσ with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
  have hh2 : h ^ 2 ≤ h := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hh1 hh.le).trans (le_of_eq (mul_one h))
  set M : Fiv5In d k →L[ℝ] Fiv5Out d k := fderiv ℝ (fiv5Out lam 1000 hkn hk l σ ρ pr pat) z with hMdef
  set I : Fiv5In d k →L[ℝ] Fiv5Out d k := (fiv5ReadCLM hkn hk pat).comp
    (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z)
    with hIdef
  set Dy : Pos d →L[ℝ] Pos d := fderiv ℝ (fun w' : Pos d =>
    (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * h) 0).1) z.2.1 with hDydef
  set DW : Pos d →L[ℝ] Pos d := fderiv ℝ (fun w' : Pos d =>
    (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') (σ * h) 0).2) z.2.1 with hDWdef
  set η : ℝ := C₁ * N ^ (50 : ℝ) * h with hηdef
  have hηeq : η = C₁ * N ^ (-(950 : ℝ)) := by
    rw [hηdef, mul_assoc, hhN, ← Real.rpow_add hN0]; norm_num
  have hη0 : 0 ≤ η := by positivity
  have hη8 : η ≤ 1 / 8 := by rw [hηeq]; exact hc950.le
  set r₁ : ℝ := 1 / 2 * (C₂ * N ^ (100 : ℝ) * h * h ^ 2) with hr₁def
  set r₂ : ℝ := 1 / 2 * (C₂ * N ^ (100 : ℝ) * h * h) with hr₂def
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hr₂0 : 0 ≤ r₂ := by positivity
  have h900 : C₂ * N ^ (100 : ℝ) * h = C₂ * N ^ (-(900 : ℝ)) := by
    rw [mul_assoc, hhN, ← Real.rpow_add hN0]; norm_num
  have hr8 : r₁ + 2 * h * r₂ ≤ 1 / 8 := by
    have e : r₁ + 2 * h * r₂ = 3 / 2 * (C₂ * N ^ (100 : ℝ) * h) * h ^ 2 := by rw [hr₁def, hr₂def]; ring
    rw [e, h900]
    have h0 : 0 ≤ C₂ * N ^ (-(900 : ℝ)) := by positivity
    have hh2' : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    have := mul_le_mul_of_nonneg_left hh2' h0
    linarith
  -- iso facts
  have hzero : ∀ (ξ : Pos d) (a : Fin 2) (i : Fin n), i.val < k - 1 →
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z
        (lowIncE d k ξ) (finProdFinEquiv (a, i)) = 0 := by
    intro ξ a i hi
    rw [hiso2]
    simp [lowIncE_apply, hi]
  have hI : ∀ ζ, I ζ = fiv5ReadCLM hkn hk pat (fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z ζ) := fun ζ => rfl
  have hB1 : ∀ ξ : Pos d, (I (lowIncE d k ξ)).1 = 0 := by
    intro ξ
    rw [hI, fiv5ReadCLM_apply]
    simp only [hzero ξ 0 ⟨0, hn0⟩ hk1, hzero ξ 1 ⟨0, hn0⟩ hk1]
    simp
  have hB2 : ∀ ξ : Pos d, (I (lowIncE d k ξ)).2.1 = 0 := by
    intro ξ
    rw [hI, fiv5ReadCLM_apply]
    funext j
    have hj := j.isLt
    exact hzero ξ _ _ (by show j.val + 1 < k - 1; omega)
  have hY : ∀ ζ, (I ζ).2.2.2 = Dy ζ.2.1 := by
    intro ζ
    rw [hI, fiv5ReadCLM_apply]
    exact (hiso3 ζ).1
  have hV : ∀ ζ, (I ζ).2.2.1 = DW ζ.2.1 := by
    intro ζ
    rw [hI, fiv5ReadCLM_apply]
    exact (hiso3 ζ).2
  have hA : ∀ ζ : Fiv5In d k, ζ.2.2 = 0 → ‖ζ‖ ≤ 4 * ‖lowXProj d k (I ζ)‖ := by
    intro ζ hζ
    have hlow2 : ∀ ξ : Pos d, ‖ξ‖ ≤ 2 * ‖DW ξ‖ := fun ξ => by
      have := half_lower_of_near_id DW hε2 hDW ξ
      linarith
    have := hAis (by rw [hσabs]; exact hh1) hlow2 ζ hζ
    rw [hI, lowXProj_apply, fiv5ReadCLM_apply]
    exact this
  -- comparison with the exact variation
  have hMI : ∀ ζ, ∃ vv : ℝ → Config d (2 * n), M ζ - I ζ =
      fiv5ReadCLM hkn hk pat (vv (σ * h) - fderiv ℝ (fun z' : Fiv5In d k =>
        grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z ζ) ∧
      (∀ j, ‖(vv (σ * h) j).1 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z ζ j).1‖ ≤
          C₁ * N ^ (50 : ℝ) * (σ * h) ^ 2 * ‖ζ‖ ∧
        ‖(vv (σ * h) j).2 - (fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') (σ * h)) z ζ j).2‖ ≤
          C₁ * N ^ (50 : ℝ) * |σ * h| * ‖ζ‖) ∧
      ‖((vv (σ * h) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 -
            (vv (σ * h) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1) -
          ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z')
              (σ * h)) z ζ (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1 -
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z')
              (σ * h)) z ζ (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).1)‖ ≤
        C₂ * N ^ (100 : ℝ) * h * (σ * h) ^ 2 * ‖ζ‖ ∧
      ‖((vv (σ * h) (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).2 -
            (vv (σ * h) (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).2) -
          ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z')
              (σ * h)) z ζ (finProdFinEquiv ((0 : Fin 2), (⟨0, hn0⟩ : Fin n)))).2 -
            (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z')
              (σ * h)) z ζ (finProdFinEquiv ((1 : Fin 2), (⟨0, hn0⟩ : Fin n)))).2)‖ ≤
        C₂ * N ^ (100 : ℝ) * h * |σ * h| * ‖ζ‖ := by
    intro ζ
    obtain ⟨vv, hv0, hvd, hMζ⟩ := hvar ζ
    have hE4 := hEz ζ vv hv0 hvd
    refine ⟨vv, ?_, hE4 (σ * h) hs, hRz ζ vv hv0 hvd hE4 (σ * h) hs⟩
    rw [map_sub, hI]
    congr 1
  have hE' : ∀ ζ, ‖M ζ - I ζ‖ ≤ η * ‖ζ‖ := by
    intro ζ
    obtain ⟨vv, he, h4, -, -⟩ := hMI ζ
    rw [he]
    refine (norm_fiv5Read_le hkn hk pat _).trans (config_norm_le_of _ (by positivity) fun j => ?_)
    obtain ⟨h41, h42⟩ := h4 j
    rw [hσsq] at h41
    rw [hσabs] at h42
    have hC := mul_nonneg (mul_nonneg hC₁ (by positivity : (0 : ℝ) ≤ N ^ (50 : ℝ))) (norm_nonneg ζ)
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, Prod.fst_sub]
      calc _ ≤ C₁ * N ^ (50 : ℝ) * h ^ 2 * ‖ζ‖ := h41
        _ ≤ C₁ * N ^ (50 : ℝ) * h * ‖ζ‖ := by gcongr
        _ = η * ‖ζ‖ := rfl
    · rw [Pi.sub_apply, Prod.snd_sub]
      exact h42
  have hr₁ : ∀ ζ, ‖(M ζ - I ζ).2.2.2‖ ≤ r₁ * ‖ζ‖ := by
    intro ζ
    obtain ⟨vv, he, -, h5, -⟩ := hMI ζ
    rw [hσsq] at h5
    rw [he, fiv5ReadCLM_apply]
    simp only [Pi.sub_apply, Prod.fst_sub]
    rw [show ∀ a b c e : Pos d, (1 / 2 : ℝ) • ((a - c) - (b - e)) = (1 / 2 : ℝ) • ((a - b) - (c - e)) from
      fun a b c e => by congr 1; abel, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc _ ≤ 1 / 2 * (C₂ * N ^ (100 : ℝ) * h * h ^ 2 * ‖ζ‖) := by linarith
      _ = r₁ * ‖ζ‖ := by rw [hr₁def]; ring
  have hr₂ : ∀ ζ, ‖(M ζ - I ζ).2.2.1‖ ≤ r₂ * ‖ζ‖ := by
    intro ζ
    obtain ⟨vv, he, -, -, h6⟩ := hMI ζ
    rw [hσabs] at h6
    rw [he, fiv5ReadCLM_apply]
    simp only [Pi.sub_apply, Prod.snd_sub]
    rw [show ∀ a b c e : Pos d, (1 / 2 : ℝ) • ((a - c) - (b - e)) = (1 / 2 : ℝ) • ((a - b) - (c - e)) from
      fun a b c e => by congr 1; abel, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc _ ≤ 1 / 2 * (C₂ * N ^ (100 : ℝ) * h * h * ‖ζ‖) := by linarith
      _ = r₂ * ‖ζ‖ := by rw [hr₂def]; ring
  -- tide
  have hY3 : ∀ ζ, fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.2) z ζ =
      (M ζ).2.2.2 := fun ζ =>
    fderiv_lowY_apply _ z hdiff ζ
  have hV3 : ∀ ζ, fderiv ℝ (fun z' : Fiv5In d k => (fiv5Out lam 1000 hkn hk l σ ρ pr pat z').2.2.1) z ζ =
      (M ζ).2.2.1 := fun ζ =>
    fderiv_lowV_apply _ z hdiff ζ
  have hP : ∀ ξ, ‖(M (lowIncE d k ξ)).2.2.2 + ((σ * h) ^ 3 / 3) •
      ((lam / N) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ)‖ ≤ ε * (h ^ 3 / N) * ‖ξ‖ := by
    intro ξ
    have e : ((σ * h) ^ 3 / 3) • ((lam / N) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ) =
        (σ * lam * h ^ 3 / (3 * N)) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ := by
      rw [smul_smul]
      congr 1
      rcases hσ with rfl | rfl <;> field_simp
    rw [e, ← hY3]
    have := (hTz ξ).2
    exact this
  have hQ : ∀ ξ, ‖(M (lowIncE d k ξ)).2.2.1 + (σ * h) ^ 2 •
      ((lam / N) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ)‖ ≤ ε * (h ^ 2 / N) * ‖ξ‖ := by
    intro ξ
    have e : (σ * h) ^ 2 • ((lam / N) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ) =
        (lam * h ^ 2 / N) • tideVec ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1 ξ := by
      rw [smul_smul, hσsq]
      congr 1
      field_simp
    rw [e, ← hV3]
    have := (hTz ξ).1
    exact this
  -- geometry of D, w
  have hD := hz.2.2.2.2.2.2.2.1
  have hDw := hz.2.2.2.2.2.2.2.2
  have hC0 : ‖(z.1 ⟨0, by omega⟩).1‖ ≤ R := by
    have := (hz.1 ⟨0, hn0⟩).1
    rw [chartC, dite_eq_left_of_eq_true (eq_true hk1)] at this
    exact this
  have hCl : ‖z.2.2‖ ≤ R := by
    have := (hz.1 l).1
    have hnl : ¬ l.val < k - 1 := by omega
    rw [chartC, dite_eq_right_of_eq_false (eq_false hnl), ite_eq_left_of_eq_true _ _ (eq_true rfl)] at this
    exact this
  have hDρ : ‖(z.1 ⟨0, by omega⟩).1 - z.2.2‖ ≤ ρ0 := by
    have := norm_sub_le (z.1 ⟨0, by omega⟩).1 z.2.2
    have := le_max_left R 1
    rw [hρ0]
    linarith
  have hwB : ‖z.2.1‖ ≤ Bw := by
    have h1 := hBk _ hκ
    have h2 : ‖(chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1).1‖ = ‖z.2.1‖ := by
      show ‖‖z.2.1‖‖ = ‖z.2.1‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h3 := norm_fst_le (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1)
    have := le_max_left Bk 0
    linarith
  have hDpos : 0 < ‖(z.1 ⟨0, by omega⟩).1 - z.2.2‖ := hδa.trans hD
  have hTn' : ‖(lam / N) • tideCLM ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1‖ ≤ lam / N * (14 * Bw / δa ^ 3) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ‖tideCLM ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1‖ ≤
        14 * ‖z.2.1‖ / ‖(z.1 ⟨0, by omega⟩).1 - z.2.2‖ ^ 3 :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => by
        rw [tideCLM_apply]
        exact norm_tideVec_le _ _ ξ (norm_pos_iff.1 hDpos)
    refine h1.trans ?_
    gcongr
  -- smallness
  have hX849 : 12 * C₁ * C₂ * (N ^ (100 : ℝ) * N ^ (50 : ℝ) * h * N) ≤ κ0 / 2 := by
    have e : N ^ (100 : ℝ) * N ^ (50 : ℝ) * h * N = N ^ (-(849 : ℝ)) := by
      rw [hhN, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add_one hN0.ne']
      norm_num
    rw [e]
    exact hc849.le
  have hsmall := lower_small_arith (N := N) (h := h) (ε := ε) (lam := lam) (δ := δa) (ρ := ρ0) (Bw := Bw)
    (C₁ := C₁) (C₂ := C₂) (N100 := N ^ (100 : ℝ)) (N50 := N ^ (50 : ℝ))
    (T := ‖(lam / N) • tideCLM ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1‖) (κ := κ0)
    hN0 hh hεpos.le hδa hρ0pos hκ0 hTn' hεK hX849
  have hlow := chart_lower_core hk M I Dy DW (η := η) (r₁ := r₁) (r₂ := r₂) (ε := ε)
    (e₁ := ε * (h ^ 3 / N)) (e₂ := ε * (h ^ 2 / N)) (σ := σ) (h := h) (c := lam / N) (δ := δa) (ρ := ρ0)
    (D := (z.1 ⟨0, by omega⟩).1 - z.2.2) (w := z.2.1)
    hη0 hη8 hE' hA hB1 hB2 hY hV hr₁0 hr₂0 hr₁ hr₂ hεpos.le hε2 hDW hDy hσ (by positivity) hh hδa hD hDρ hDw
    (by positivity) (by positivity) hP hQ hsmall
  -- final constants
  have hτκ : 2 / 3 * h ^ 3 * (lam / N) * δa / ρ0 ^ 4 = κ0 * (h ^ 3 / N) := by
    rw [hκ0]
    field_simp
  obtain ⟨hTpos, hfinal⟩ := lower_final_arith (r := r₁ + 2 * h * r₂) (Cc := Cc) (L0 := L0) hN1 hh hh1 hη0 hη8
    (add_nonneg hr₁0 (mul_nonneg (by positivity) hr₂0)) hr8 hκ0pos hCcpos hL0 hL0N hτκ hhN
  have hM : ∀ ζ, (schurConst 8 η (r₁ + 2 * h * r₂) (2 / 3 * h ^ 3 * (lam / N) * δa / ρ0 ^ 4) *
      (2 + 2 * h))⁻¹ * ‖ζ‖ ≤ ‖M ζ‖ := fun ζ => by
    rw [inv_mul_le_iff₀ hTpos]
    exact hlow ζ
  have hfin := fiv5F_lower_of_out lam 1000 hkn hk l σ ρ pr pat x (inv_nonneg.2 hTpos.le) hM v
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) hfin
  rw [Real.rpow_neg hN0.le]
  exact hfinal

/-- L6 with L4 discharged (`chart_e1_gen_of_ode`); premises L3b, L3c, L5 until they are staged. -/
theorem chartLower_of_tide_of_premises (d : ℕ) (hOde : ChartLowerSplit.IsoVarOdeP d)
    (hAiso : ChartLowerSplit.IsoALowerP d) (hRel : ChartLowerSplit.ChartRelVarP d)
    (hT : ChartPkgSplit.ChartTideP d) : ChartPkgSplit.ChartLowerP d :=
  chartLower_of_tide_core d (chart_e1_gen_of_ode d hOde) hAiso hRel hT

/-- **L6 (`ChartLowerAsmP`)**, conditional on L3b, L3c (lane W) and L5 (lane U) as explicit premises. -/
theorem chartLowerAsm_of_premises (d : ℕ) (hOde : ChartLowerSplit.IsoVarOdeP d)
    (hAiso : ChartLowerSplit.IsoALowerP d) (hRel : ChartLowerSplit.ChartRelVarP d) :
    ChartLowerSplit.ChartLowerAsmP d := fun _ hT =>
  chartLower_of_tide_of_premises d hOde hAiso hRel hT

end KineticRiesz.Impl.LaneG.FailEnt
