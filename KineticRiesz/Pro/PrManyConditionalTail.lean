module
public import KineticRiesz.Pro.PrManyConditionalLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open KineticRiesz.Pro.Class (Vertex massKept trimmed)

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ} {c u : ℝ}
  {μ h : Phase d → ℝ}

def pairResidual (s M : ℝ) (w : Phase d × Phase d) : ℝ :=
  |rieszPotential s (w.1.1-w.2.1) - clip M (rieszPotential s (w.1.1-w.2.1))|

theorem pairResidual_measurable (s M : ℝ) : Measurable (pairResidual (d := d) s M) := by
  have h : Measurable (fun w : Phase d × Phase d => rieszPotential s (w.1.1-w.2.1)) :=
    (restore_measurable_rieszPotential (d := d) s).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hC : Measurable (clip M) := measurable_const.max (measurable_const.min measurable_id)
  exact (h.sub (hC.comp h)).abs

/-- The physical clipping estimate on one distinct-grid pair after conditioning.
Both the exponent and the unregularized potential are exactly those of the theorem. -/
theorem clipped_pair_tail (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    {i j : Fin n} (hij : i ≠ j) (a : GridIdx (side i)) (b : GridIdx (side j))
    (s : ℝ) {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) :
    (∫⁻ Z, ENNReal.ofReal (pairResidual s M (pairV (hq := hq) e U a b Z))
      ∂(prodLaw (trimmed μ u) n)) ≤
        (ENNReal.ofReal (massKept μ u)^2)⁻¹ * ENNReal.ofReal (M^(1-p)) *
          (∫⁻ w : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (w.1.1-w.2.1)|^p)
            ∂((densMeas μ).prod (densMeas μ))) := by
  let F := pairV (hq := hq) e U a b
  let P := prodLaw (trimmed μ u) n
  let Q := (densMeas μ).prod (densMeas μ)
  let c := ENNReal.ofReal (massKept μ u)^2
  let D := ENNReal.ofReal (M^(1-p))
  let W := fun w : Phase d × Phase d => ENNReal.ofReal (|rieszPotential s (w.1.1-w.2.1)|^p)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (((restore_measurable_rieszPotential s).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).abs.pow_const p)
  have hF : Measurable F := pairV_measurable e U a b
  have hC := pair_trim_vertex_dom e U hb hu ha hm hij a b
  have hc : c ≠ 0 := by dsimp [c]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 ha).ne'
  have hct : c ≠ ⊤ := by dsimp [c]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hZ : ∫⁻ x, W x ∂(P.map F) ≤ c⁻¹ * ∫⁻ x, W x ∂Q := by
    have hl := lintegral_mono' hC (le_rfl : W ≤ W)
    rw [lintegral_smul_measure,smul_eq_mul] at hl
    calc _ = c⁻¹ * (c * ∫⁻ x, W x ∂(P.map F)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hl
  calc
    _ = ∫⁻ w, ENNReal.ofReal (pairResidual s M w) ∂(P.map F) :=
      (lintegral_map (pairResidual_measurable s M).ennreal_ofReal hF).symm
    _ ≤ ∫⁻ w, D * W w ∂(P.map F) := lintegral_mono (fun w => by
      dsimp only [D,W]
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
      exact ENNReal.ofReal_le_ofReal (clip_error_rpow hM hp))
    _ = D * (∫⁻ w, W w ∂(P.map F)) := lintegral_const_mul _ hW
    _ ≤ _ := (mul_le_mul' le_rfl hZ).trans_eq (by ac_rfl)

/-- The sum of all ordered distinct-grid clipping errors, in physical N normalization. -/
def totalPairResidual (e : Fin N ≃ Vertex side) (U : Config d N) (s M : ℝ)
    (Z : Config d n) : ℝ :=
  (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    ∑ a : GridIdx (side i), ∑ b : GridIdx (side j),
      pairResidual s M (pairV (hq := hq) e U a b Z))

theorem totalPairResidual_measurable (e : Fin N ≃ Vertex side) (U : Config d N) (s M : ℝ) :
    Measurable (totalPairResidual (hq := hq) e U s M) := by
  unfold totalPairResidual
  exact (((Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun a _ =>
        Finset.measurable_fun_sum _ fun b _ =>
          (pairResidual_measurable s M).comp (pairV_measurable (hq := hq) e U a b))).const_mul _).const_mul _

theorem totalPairResidual_lintegral (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    (s : ℝ) {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) :
    (∫⁻ Z, ENNReal.ofReal (totalPairResidual (hq := hq) e U s M Z)
      ∂(prodLaw (trimmed μ u) n)) ≤
        (ENNReal.ofReal (massKept μ u)^2)⁻¹ * ENNReal.ofReal (M^(1-p)) *
          (∫⁻ w : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (w.1.1-w.2.1)|^p)
            ∂((densMeas μ).prod (densMeas μ))) := by
  let P := prodLaw (trimmed μ u) n
  let W := fun w : Phase d × Phase d => ENNReal.ofReal (|rieszPotential s (w.1.1-w.2.1)|^p)
  let D := (ENNReal.ofReal (massKept μ u)^2)⁻¹ * ENNReal.ofReal (M^(1-p)) *
    ∫⁻ w, W w ∂((densMeas μ).prod (densMeas μ))
  let H := fun (i j : Fin n) (a : GridIdx (side i)) (b : GridIdx (side j)) =>
    fun Z => ENNReal.ofReal (pairResidual s M (pairV (hq := hq) e U a b Z))
  have hH (i j : Fin n) (a : GridIdx (side i)) (b : GridIdx (side j)) : Measurable (H i j a b) :=
    (pairResidual_measurable s M).ennreal_ofReal.comp (pairV_measurable e U a b)
  by_cases hN : N = 0
  · simp [hN,totalPairResidual]
  have hNr : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNf : (N:ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hZ (z : Config d n) :
      ENNReal.ofReal (totalPairResidual (hq := hq) e U s M z) =
        (N:ℝ≥0∞)⁻¹ * ((N:ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), H i j a b z) := by
    simp only [totalPairResidual,H,ENNReal.ofReal_mul (inv_nonneg.2 hNr.le),
      ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
    congr 2
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by repeat' first | exact abs_nonneg _ | refine Finset.sum_nonneg fun _ _ => ?_)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by repeat' first | exact abs_nonneg _ | refine Finset.sum_nonneg fun _ _ => ?_)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by repeat' first | exact abs_nonneg _ | refine Finset.sum_nonneg fun _ _ => ?_)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by repeat' first | exact abs_nonneg _ | refine Finset.sum_nonneg fun _ _ => ?_)]
  calc
    _ ≤ (N:ℝ≥0∞)⁻¹ * ((N:ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), D) := by
      calc
        _ = (N:ℝ≥0∞)⁻¹ * ((N:ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), ∫⁻ Z, H i j a b Z ∂P) := by
          simp_rw [hZ,lintegral_const_mul' _ _ hNf]
          rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
            Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ => hH _ _ _ _)]
          congr 2
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
            Finset.measurable_fun_sum _ fun _ _ => hH _ _ _ _)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_fun_sum _ fun _ _ => hH _ _ _ _)]
          exact Finset.sum_congr rfl fun a _ => lintegral_finsetSum _ (fun b _ => hH i j a b)
        _ ≤ _ := by
          gcongr _ * (_ * ?_)
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine (Finset.sum_le_sum (g := fun j => ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), D)
            fun j hj => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
          exact clipped_pair_tail e U hb hu ha hm (Finset.mem_erase.1 hj).1.symm a b s hM hp
    _ = D := by
      rw [Finset.sum_comm (s := Finset.univ)]
      have hsumC (C : ℝ≥0∞) : (∑ i : Fin n, ∑ _a : GridIdx (side i), C) = (N:ℝ≥0∞)*C := by
        have hσ : (∑ v : Vertex side, C) = ∑ i : Fin n, ∑ _a : GridIdx (side i), C := by
          exact Fintype.sum_sigma (fun _ : Vertex side => C)
        rw [← hσ,Finset.sum_const,Finset.card_univ,← Fintype.card_congr e,
          Fintype.card_fin,nsmul_eq_mul]
      have hsum : (∑ i : Fin n, ∑ a : GridIdx (side i), D) = (N:ℝ≥0∞)*D := hsumC D
      have hsum' : (∑ j : Fin n, ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), D) =
          (N:ℝ≥0∞)*((N:ℝ≥0∞)*D) := by
        calc
          _ = ∑ j : Fin n, ∑ b : GridIdx (side j), ∑ i : Fin n, ∑ a : GridIdx (side i), D := by
            exact Finset.sum_congr rfl fun j _ => by simp_rw [Finset.sum_comm (s := Finset.univ (α := GridIdx (side j)))]
          _ = _ := by simp_rw [hsum]; exact hsumC _
      have hN0 : (N:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hN
      rw [hsum',← mul_assoc (N:ℝ≥0∞)⁻¹ (N:ℝ≥0∞),ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N),
        one_mul,← mul_assoc,ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N),one_mul]

end KineticRiesz.Pro.PrMany
