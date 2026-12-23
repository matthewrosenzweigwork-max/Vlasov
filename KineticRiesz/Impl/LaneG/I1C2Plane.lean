module

public import KineticRiesz.Impl.LaneG.I1C2Smooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# I1-C2, node C2-5 (planar part): iterated derivatives of `q ↦ planeMap A B (f p)` (lane F)

For `q = (p, A, B)` and a `C²` scalar profile `f : ℝ → ℂ`, at a point with `‖A‖ = ‖B‖ = 1`,
`‖D^j_q planeMap A B (f p)‖ ≤ 4 (|f| + |f'| + |f''|)(p)` for `j ≤ 2` (Leibniz rule
`norm_iteratedFDeriv_smul_le`; the frame enters linearly). This is the reduction of eq:logcrude to
the scalar `p`-derivatives (source l.5966-5974: "Rotation derivatives are immediate").

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Iterated derivatives of a continuous linear map, orders `≤ 2`. -/
theorem norm_iteratedFDeriv_clm_le (L : E →L[ℝ] F) (x : E) {m : ℕ} (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (⇑L) x‖ ≤ max ‖L x‖ ‖L‖ := by
  interval_cases m
  · rw [norm_iteratedFDeriv_zero]; exact le_max_left _ _
  · rw [norm_iteratedFDeriv_one, L.fderiv]; exact le_max_right _ _
  · rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
    rw [hf, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]
    exact le_max_of_le_right (norm_nonneg _)

/-- A `C²` scalar profile of the first coordinate, read through a norm-`≤ 1` functional. -/
theorem norm_iteratedFDeriv_fst_le {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (ℓ : ℂ →L[ℝ] ℝ)
    (hℓ : ‖ℓ‖ ≤ 1) (x : ℝ × E) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × E => ℓ (f q.1)) x‖ ≤ ‖iteratedDeriv i f x.1‖ := by
  have hfst : ContDiff ℝ 2 (f ∘ (ContinuousLinearMap.fst ℝ ℝ E)) :=
    hf.comp (ContinuousLinearMap.fst ℝ ℝ E).contDiff
  have h1 := ℓ.norm_iteratedFDeriv_comp_left (f := f ∘ (ContinuousLinearMap.fst ℝ ℝ E)) (x := x)
    hfst.contDiffAt (by exact_mod_cast hi)
  rw [(ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)] at h1
  have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f x.1)
    (fun _ : Fin i => ContinuousLinearMap.fst ℝ ℝ E)
  have h3 : ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ E‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  have h4 : ‖(iteratedFDeriv ℝ i f x.1).compContinuousLinearMap
      (fun _ : Fin i => ContinuousLinearMap.fst ℝ ℝ E)‖ ≤ ‖iteratedFDeriv ℝ i f x.1‖ :=
    h2.trans (mul_le_of_le_one_right (norm_nonneg _) h3)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc _ = ‖iteratedFDeriv ℝ i (⇑ℓ ∘ (f ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ E))) x‖ := rfl
    _ ≤ _ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ i f x.1‖ := mul_le_mul hℓ h4 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `sum_{i ≤ j} C(j,i) a_i b_{j-i}` with `b ≤ 1`, `j ≤ 2`. -/
theorem leibniz_two_le {j : ℕ} (hj : j ≤ 2) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i ≤ 2, b i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) :
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * b (j - i) ≤ 2 * (a 0 + a 1 + a 2) := by
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
  have e : ∀ i ≤ 2, ∀ c : ℝ, 0 ≤ c → c ≤ 2 → c * a i * b (j - i) ≤ 2 * a i := fun i _ c hc0 hc2 =>
    calc c * a i * b (j - i) ≤ 2 * a i * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc2 (ha i)) (hb _ (by omega)) (hb0 _)
            (by linarith [ha i])
      _ = 2 * a i := mul_one _
  interval_cases j
  · simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one]
    have := e 0 (by norm_num) 1 zero_le_one one_le_two
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := e 0 (by norm_num) (Nat.choose 1 0) (by positivity) (by norm_num)
    have h1 := e 1 (by norm_num) (Nat.choose 1 1) (by positivity) (by norm_num)
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := e 0 (by norm_num) (Nat.choose 2 0) (by positivity) (by norm_num)
    have h1 := e 1 (by norm_num) (Nat.choose 2 1) (by positivity) (by norm_num)
    have h2 := e 2 (by norm_num) (Nat.choose 2 2) (by positivity) (by norm_num)
    linarith

/-- eq:logcrude, frame part: `‖D^j_q planeMap A B (f p)‖ ≤ 4 (|f| + |f'| + |f''|)`. -/
theorem norm_iteratedFDeriv_planeMap_le {d : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (x : ℝ × Pos d × Pos d) (hA : ‖x.2.1‖ = 1) (hB : ‖x.2.2‖ = 1) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) x‖ ≤
      4 * (‖f x.1‖ + ‖deriv f x.1‖ + ‖iteratedDeriv 2 f x.1‖) := by
  set LA := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Pos d × Pos d)) with hLA
  set LB := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Pos d × Pos d)) with hLB
  have hLAn : ‖LA‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hLBn : ‖LB‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_snd_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hre : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM_norm.le
  have him : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM_norm.le
  have hg : ∀ ℓ : ℂ →L[ℝ] ℝ, ContDiff ℝ 2 (fun q : ℝ × Pos d × Pos d => ℓ (f q.1)) := fun ℓ =>
    ℓ.contDiff.comp (hf.comp contDiff_fst)
  have hsplit : (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) =
      (fun q => Complex.reCLM (f q.1) • LA q) + (fun q => Complex.imCLM (f q.1) • LB q) := by
    funext q; rfl
  have hsm : ∀ (ℓ : ℂ →L[ℝ] ℝ) (L : (ℝ × Pos d × Pos d) →L[ℝ] Pos d), ‖ℓ‖ ≤ 1 → ‖L‖ ≤ 1 →
      ‖L x‖ ≤ 1 → ‖iteratedFDeriv ℝ j (fun q => ℓ (f q.1) • L q) x‖ ≤
        2 * (‖f x.1‖ + ‖deriv f x.1‖ + ‖iteratedDeriv 2 f x.1‖) := by
    intro ℓ L hℓ hL hLx
    refine (norm_iteratedFDeriv_smul_le (hg ℓ) L.contDiff x (by exact_mod_cast hj)).trans ?_
    have hle : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => ℓ (f q.1)) x‖ *
            ‖iteratedFDeriv ℝ (j - i) (⇑L) x‖ ≤
          (j.choose i : ℝ) * ‖iteratedDeriv i f x.1‖ * ‖iteratedFDeriv ℝ (j - i) (⇑L) x‖ := by
      intro i hi
      have hi2 : i ≤ 2 := by rw [Finset.mem_range] at hi; omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_fst_le hf ℓ hℓ x hi2) (by positivity)) (norm_nonneg _)
    refine (Finset.sum_le_sum hle).trans ?_
    have := leibniz_two_le hj (fun i => ‖iteratedDeriv i f x.1‖)
      (fun m => ‖iteratedFDeriv ℝ m (⇑L) x‖) (fun _ => norm_nonneg _)
      (fun m hm => (norm_iteratedFDeriv_clm_le L x hm).trans (max_le hLx hL))
      (fun _ => norm_nonneg _)
    simpa [iteratedDeriv_one] using this
  have hcA : ContDiffAt ℝ j (fun q : ℝ × Pos d × Pos d => Complex.reCLM (f q.1) • LA q) x :=
    ((hg _).smul LA.contDiff).contDiffAt.of_le (by exact_mod_cast hj)
  have hcB : ContDiffAt ℝ j (fun q : ℝ × Pos d × Pos d => Complex.imCLM (f q.1) • LB q) x :=
    ((hg _).smul LB.contDiff).contDiffAt.of_le (by exact_mod_cast hj)
  rw [hsplit, iteratedFDeriv_add_apply hcA hcB]
  refine (norm_add_le _ _).trans ?_
  have h1 := hsm Complex.reCLM LA hre hLAn (by rw [show LA x = x.2.1 from rfl, hA])
  have h2 := hsm Complex.imCLM LB him hLBn (by rw [show LB x = x.2.2 from rfl, hB])
  linarith

end KineticRiesz.Impl.LaneG.I1C2
