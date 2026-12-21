module

public import KineticRiesz.Impl.LaneVA.FlowCDV5bCore
public import KineticRiesz.Impl.LaneV.FlowPsiQBd
public import KineticRiesz.Impl.LaneV.FlowSepChartC

/-!
# [FLOW-CD] v2 node V6-c: eq:logcrude through the chart on `fiv5SEc` (lane V)

`V6cP` of FLOWCD_D_SPLIT_v2 (2613c191), proved for every `d` (`v6c_holds`). For fixed `t`, member `a` of group `i` of
`g z = chartG … z t` is `(C_i z + t P_i z, P_i z) + chartW … z i t a`, where `z ↦ (C_i z, P_i z)` is affine with linear
part of norm `≤ 1` (`chartCP_affine`) and `chartW … z i t a` is constant for `i ≠ 0` and equals `±(F₁, F₂)(z.2.1)` for
`i = 0`, with `F = Psi(chartK … w) t 0`. Within a group the affine parts cancel, and the difference of the two members of
pair `0` is `±2 F₁(z.2.1)`. Part b (`psiQ_iter_bound`) bounds `D^i F₁` by `C N² |F₁|` and `D^i F₂` by `C N²`, and
`Psi_window` bounds `|F₁|`. Projections of the first and second variations are `iteratedFDeriv` of the projected maps
(`clm_var1_le`, `clm_var2_le`); the composition with `z ↦ z.2.1` costs a factor `2` (`iter_comp_w_le`).
For `d < 2`, `fiv5SEc` is empty (`capRef = 0` and the cap clause fails). `chartG` is imported from lane VA's
`FlowCDV5bCore` (single definition). Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCDSplit

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneV
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneVA

variable {d : ℕ}

/-- The diagonal second variation is the second iterated derivative on the diagonal. -/
theorem fderiv2_eq_iter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (ν : E) :
    fderiv ℝ (fun z' => fderiv ℝ f z' ν) z ν = iteratedFDeriv ℝ 2 f z ![ν, ν] := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdf (differentiableAt_const ν), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply]
  simp

/-- A projected first variation is bounded by the first derivative of the projected map. -/
theorem clm_var1_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (L : F →L[ℝ] G) (ν : E) :
    ‖L (fderiv ℝ f z ν)‖ ≤ ‖iteratedFDeriv ℝ 1 (L ∘ f) z‖ * ‖ν‖ := by
  have e : L (fderiv ℝ f z ν) = iteratedFDeriv ℝ 1 (L ∘ f) z ![ν] := by
    rw [L.iteratedFDeriv_comp_left hf (i := 1) (by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num))]
    simp [iteratedFDeriv_one_apply]
  rw [e]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp

/-- A projected diagonal second variation is bounded by the second derivative of the projected map. -/
theorem clm_var2_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (L : F →L[ℝ] G) (ν : E) :
    ‖L (fderiv ℝ (fun z' => fderiv ℝ f z' ν) z ν)‖ ≤ ‖iteratedFDeriv ℝ 2 (L ∘ f) z‖ * ‖ν‖ ^ 2 := by
  have e : L (fderiv ℝ (fun z' => fderiv ℝ f z' ν) z ν) = iteratedFDeriv ℝ 2 (L ∘ f) z ![ν, ν] := by
    rw [fderiv2_eq_iter hf ν, L.iteratedFDeriv_comp_left hf (i := 2) le_rfl]
    simp
  rw [e]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp [Fin.prod_univ_two, sq]

/-- Affine map plus a `C²` map: the affine part contributes at most the norm of its linear part. -/
theorem iter_aff_add_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Λ : E →L[ℝ] G) (c : G) {B : E → G} {z : E} (hB : ContDiffAt ℝ 2 B z) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun z' => Λ z' + c + B z') z‖ ≤ ‖Λ‖ + ‖iteratedFDeriv ℝ i B z‖ := by
  have hA : ContDiffAt ℝ i (fun z' => Λ z' + c) z := (Λ.contDiff.add contDiff_const).contDiffAt
  have hB' : ContDiffAt ℝ i B z := hB.of_le (by exact_mod_cast hi2)
  have hfun : (fun z' => Λ z' + c + B z') = (fun z' => Λ z' + c) + B := rfl
  rw [hfun, iteratedFDeriv_add_apply hA hB']
  have hfd : fderiv ℝ (fun z' => Λ z' + c) = fun _ => Λ :=
    funext fun z' => ((Λ.hasFDerivAt).add_const c).fderiv
  have h1 : ‖iteratedFDeriv ℝ i (fun z' => Λ z' + c) z‖ ≤ ‖Λ‖ := by
    interval_cases i
    · rw [norm_iteratedFDeriv_one, hfd]
    · rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by norm_num)]
      simp
  exact (norm_add_le _ _).trans (by linarith)

/-- Composition with `z ↦ z.2.1` (norm `≤ 1`, affine): Faà di Bruno with `D = 1` costs `i! ≤ 2`. -/
theorem iter_comp_w_le {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Pos d → G)
    {s : Set (Pos d)} (hs : IsOpen s) (hF : ContDiffOn ℝ 2 F s) {z : Fiv5In d k} (hz : z.2.1 ∈ s) {i : ℕ}
    (hi : i ≤ 2) {Bd : ℝ} (hB : ∀ j : ℕ, j ≤ i → ‖iteratedFDeriv ℝ j F z.2.1‖ ≤ Bd) :
    ‖iteratedFDeriv ℝ i (fun z' : Fiv5In d k => F z'.2.1) z‖ ≤ 2 * Bd := by
  set π : Fiv5In d k →L[ℝ] Pos d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    (ContinuousLinearMap.snd ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)) with hπ
  have hπn : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (norm_fst_le x.2).trans (norm_snd_le x)
  have hs' : IsOpen (π ⁻¹' s) := hs.preimage π.continuous
  have hz' : z ∈ π ⁻¹' s := hz
  have hB0 : 0 ≤ Bd := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hfd : fderiv ℝ π = fun _ => π := funext fun _ => π.fderiv
  have h := norm_iteratedFDerivWithin_comp_le (n := i) (N := 2) hF π.contDiff.contDiffOn
    (by exact_mod_cast hi) hs.uniqueDiffOn hs'.uniqueDiffOn (Set.mapsTo_preimage π s) hz' (C := Bd) (D := 1)
    (fun j hj => by
      show ‖iteratedFDerivWithin ℝ j F s z.2.1‖ ≤ Bd
      rw [iteratedFDerivWithin_of_isOpen j hs hz]; exact hB j hj)
    (fun j hj1 hj2 => by
      rw [iteratedFDerivWithin_of_isOpen j hs' hz', one_pow]
      have hj3 : j ≤ 2 := hj2.trans hi
      interval_cases j
      · rw [norm_iteratedFDeriv_one, π.fderiv]; exact hπn
      · rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by norm_num)]
        simp)
  rw [iteratedFDerivWithin_of_isOpen i hs' hz'] at h
  have hfac : (i.factorial : ℝ) ≤ 2 := by interval_cases i <;> norm_num
  calc ‖iteratedFDeriv ℝ i (fun z' : Fiv5In d k => F z'.2.1) z‖ = ‖iteratedFDeriv ℝ i (F ∘ π) z‖ := rfl
    _ ≤ i.factorial * Bd * 1 ^ i := h
    _ ≤ 2 * Bd := by rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_right hfac hB0

/-- Centres and boosts of a group are affine in the chart input, with linear parts of norm `≤ 1`. -/
theorem chartCP_affine {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d) (i : Fin n) :
    ∃ (ΛC ΛP : Fiv5In d k →L[ℝ] Pos d) (cC cP : Pos d), ‖ΛC‖ ≤ 1 ∧ ‖ΛP‖ ≤ 1 ∧
      ∀ z' : Fiv5In d k, chartC l ρ z' i = ΛC z' + cC ∧ chartP ρ z' i = ΛP z' + cP := by
  by_cases h : i.val < k - 1
  · set π₀ : Fiv5In d k →L[ℝ] Pos d × Pos d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => Pos d × Pos d) ⟨i.val, h⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)) with hπ₀
    have hπ₀n : ∀ x : Fiv5In d k, ‖π₀ x‖ ≤ ‖x‖ := fun x => by
      show ‖x.1 ⟨i.val, h⟩‖ ≤ ‖x‖
      exact (norm_le_pi_norm x.1 ⟨i.val, h⟩).trans (norm_fst_le x)
    refine ⟨(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp π₀,
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp π₀, 0, 0, ?_, ?_, fun z' => ⟨?_, ?_⟩⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact (norm_fst_le (π₀ x)).trans (hπ₀n x)
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact (norm_snd_le (π₀ x)).trans (hπ₀n x)
    · simp [chartC, h, hπ₀]
    · simp [chartP, h, hπ₀]
  · by_cases hl : i = l
    · refine ⟨(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.snd ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)), 0, 0, (ρ i).2.1, ?_,
        by simp, fun z' => ⟨?_, ?_⟩⟩
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          rw [one_mul]; exact (norm_snd_le x.2).trans (norm_snd_le x)
      · subst hl; simp [chartC, h]
      · simp [chartP, h]
    · refine ⟨0, 0, (ρ i).1, (ρ i).2.1, by simp, by simp, fun z' => ⟨?_, ?_⟩⟩
      · simp [chartC, h, hl]
      · simp [chartP, h]

/-- **[V6-c] pointwise.** The four eq:logcrude bounds at one chart point, from the pair-0 data. -/
theorem v6c_point {n k : ℕ} (lam : ℝ) (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} {t : ℝ} (ht1 : |t| ≤ 1)
    {F1 F2 : Pos d → Pos d} {s : Set (Pos d)} (hso : IsOpen s) (hzs : z.2.1 ∈ s)
    (hF1c : ContDiffOn ℝ 2 F1 s) (hF2c : ContDiffOn ℝ 2 F2 s)
    (hW0 : ∀ i : Fin n, i.val = 0 → ∀ (z' : Fiv5In d k) (a : Fin 2),
      chartW lam σ ρ pr z' i t a = if a = 0 then (F1 z'.2.1, F2 z'.2.1) else -(F1 z'.2.1, F2 z'.2.1))
    (hWk : ∀ i : Fin n, i.val ≠ 0 → ∀ (z' : Fiv5In d k) (a : Fin 2),
      chartW lam σ ρ pr z' i t a = chartW lam σ ρ pr z i t a)
    {Cb Y0 C' : ℝ} (hCb : 0 ≤ Cb) (hN1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
    (hF : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i F1 z.2.1‖ ≤ Cb * ((2 * n : ℕ) : ℝ) ^ 2 * ‖F1 z.2.1‖ ∧
      ‖iteratedFDeriv ℝ i F2 z.2.1‖ ≤ Cb * ((2 * n : ℕ) : ℝ) ^ 2)
    (hY : ‖F1 z.2.1‖ ≤ Y0) (hC' : 2 + 4 * Cb * (Y0 + 1) ≤ C') (ν : Fiv5In d k) :
      (∀ j j' : Fin (2 * n), j' ≠ j → grpOf j' = grpOf j →
        ‖(fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j).1 -
            (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j').1‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ∧
        ‖(fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j).1 -
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j').1‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ^ 2) ∧
      ∀ j : Fin (2 * n),
        ‖fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j‖ ≤ C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ∧
        ‖fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ^ 2 := by
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNdef
  set Y : ℝ := ‖F1 z.2.1‖ with hYdef
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  have hY00 : 0 ≤ Y := norm_nonneg _
  have hY0 : 0 ≤ Y0 := hY00.trans hY
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'
  have hF1z : ContDiffAt ℝ 2 F1 z.2.1 := hF1c.contDiffAt (hso.mem_nhds hzs)
  have hF2z : ContDiffAt ℝ 2 F2 z.2.1 := hF2c.contDiffAt (hso.mem_nhds hzs)
  have hπ : ContDiffAt ℝ 2 (fun z' : Fiv5In d k => z'.2.1) z := (contDiff_fst.comp contDiff_snd).contDiffAt
  have hWc : ∀ (i : Fin n) (a : Fin 2), ContDiffAt ℝ 2 (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t a) z := by
    intro i a
    by_cases hi : i.val = 0
    · have hq : ContDiffAt ℝ 2 (fun z' : Fiv5In d k => (F1 z'.2.1, F2 z'.2.1)) z :=
        (hF1z.comp z hπ).prodMk (hF2z.comp z hπ)
      by_cases ha : a = 0
      · rw [show (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t a) = fun z' => (F1 z'.2.1, F2 z'.2.1) from
          funext fun z' => (hW0 i hi z' a).trans (if_pos ha)]
        exact hq
      · rw [show (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t a) = fun z' => -(F1 z'.2.1, F2 z'.2.1) from
          funext fun z' => (hW0 i hi z' a).trans (if_neg ha)]
        exact hq.neg
    · rw [show (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t a) = fun _ => chartW lam σ ρ pr z i t a from
        funext fun z' => hWk i hi z' a]
      exact contDiffAt_const
  have hg : ContDiffAt ℝ 2 (fun z'' : Fiv5In d k => chartG lam l σ ρ pr z'' t) z := by
    unfold chartG grpConfig
    rw [contDiffAt_pi]
    intro j
    have hW := hWc (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    have hC := (contDiff_chartC (k := k) l ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
    have hP := (contDiff_chartP (k := k) ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
    exact ((hC.add (hP.const_smul t)).add hW.fst).prodMk (hP.add hW.snd)
  -- the isolated orbit parts
  have hB1 : ∀ (i : Fin n) (a : Fin 2) (m : ℕ), 1 ≤ m → m ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) z‖ ≤ 2 * (Cb * N ^ 2 * Y) := by
    intro i a m hm1 hm2
    have hb : ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j F1 z.2.1‖ ≤ Cb * N ^ 2 * Y := fun j hj => (hF j (hj.trans hm2)).1
    by_cases hi : i.val = 0
    · by_cases ha : a = 0
      · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) = fun z' => F1 z'.2.1 from
          funext fun z' => by rw [hW0 i hi z' a, if_pos ha]]
        exact iter_comp_w_le F1 hso hF1c hzs hm2 hb
      · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) = -fun z' => F1 z'.2.1 from
          funext fun z' => by rw [hW0 i hi z' a, if_neg ha]; rfl, iteratedFDeriv_neg_apply, norm_neg]
        exact iter_comp_w_le F1 hso hF1c hzs hm2 hb
    · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) = fun _ => (chartW lam σ ρ pr z i t a).1 from
        funext fun z' => by rw [hWk i hi z' a], iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  have hB2 : ∀ (i : Fin n) (a : Fin 2) (m : ℕ), 1 ≤ m → m ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) z‖ ≤ 2 * (Cb * N ^ 2) := by
    intro i a m hm1 hm2
    have hb : ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j F2 z.2.1‖ ≤ Cb * N ^ 2 := fun j hj => (hF j (hj.trans hm2)).2
    by_cases hi : i.val = 0
    · by_cases ha : a = 0
      · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) = fun z' => F2 z'.2.1 from
          funext fun z' => by rw [hW0 i hi z' a, if_pos ha]]
        exact iter_comp_w_le F2 hso hF2c hzs hm2 hb
      · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) = -fun z' => F2 z'.2.1 from
          funext fun z' => by rw [hW0 i hi z' a, if_neg ha]; rfl, iteratedFDeriv_neg_apply, norm_neg]
        exact iter_comp_w_le F2 hso hF2c hzs hm2 hb
    · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) = fun _ => (chartW lam σ ρ pr z i t a).2 from
        funext fun z' => by rw [hWk i hi z' a], iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  -- row bounds for the two components
  have hrow1 : ∀ (j : Fin (2 * n)) (m : ℕ), 1 ≤ m → m ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).1) z‖ ≤ C' * N ^ 2 := by
    intro j m hm1 hm2
    obtain ⟨ΛC, ΛP, cC, cP, hΛC, hΛP, hCP⟩ := chartCP_affine (k := k) l ρ (finProdFinEquiv.symm j).2
    have hfun : (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).1) = fun z' => (ΛC + t • ΛP) z' + (cC + t • cP) +
        (chartW lam σ ρ pr z' (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).1 := by
      funext z'
      show chartC l ρ z' (finProdFinEquiv.symm j).2 + t • chartP ρ z' (finProdFinEquiv.symm j).2 +
        (chartW lam σ ρ pr z' (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).1 = _
      rw [(hCP z').1, (hCP z').2]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add]
      abel
    rw [hfun]
    have hΛ : ‖ΛC + t • ΛP‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg ΛP, abs_nonneg t]
    refine (iter_aff_add_le (ΛC + t • ΛP) (cC + t • cP) (hWc _ _).fst hm1 hm2).trans ?_
    have hb := hB1 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 m hm1 hm2
    have hCb' : Cb * N ^ 2 * Y ≤ Cb * N ^ 2 * Y0 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hC' (by positivity : (0 : ℝ) ≤ N ^ 2),
      mul_nonneg (mul_nonneg hCb hY0) (by positivity : (0 : ℝ) ≤ N ^ 2)]
  have hrow2 : ∀ (j : Fin (2 * n)) (m : ℕ), 1 ≤ m → m ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).2) z‖ ≤ C' * N ^ 2 := by
    intro j m hm1 hm2
    obtain ⟨ΛC, ΛP, cC, cP, hΛC, hΛP, hCP⟩ := chartCP_affine (k := k) l ρ (finProdFinEquiv.symm j).2
    have hfun : (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).2) = fun z' => ΛP z' + cP +
        (chartW lam σ ρ pr z' (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).2 := by
      funext z'
      show chartP ρ z' (finProdFinEquiv.symm j).2 +
        (chartW lam σ ρ pr z' (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).2 = _
      rw [(hCP z').2]
    rw [hfun]
    refine (iter_aff_add_le ΛP cP (hWc _ _).snd hm1 hm2).trans ?_
    have hb := hB2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 m hm1 hm2
    nlinarith [mul_le_mul_of_nonneg_right hC' (by positivity : (0 : ℝ) ≤ N ^ 2),
      mul_nonneg (mul_nonneg hCb hY0) (by positivity : (0 : ℝ) ≤ N ^ 2)]
  -- pair bounds
  have hpair : ∀ j j' : Fin (2 * n), j' ≠ j → grpOf j' = grpOf j → ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).1 - (chartG lam l σ ρ pr z' t j').1) z‖ ≤
        C' * N ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ := by
    intro j j' hjj hgrp m hm1 hm2
    have hgrp' : (finProdFinEquiv.symm j').2 = (finProdFinEquiv.symm j).2 := hgrp
    have haa : (finProdFinEquiv.symm j').1 ≠ (finProdFinEquiv.symm j).1 := fun h =>
      hjj (finProdFinEquiv.symm.injective (Prod.ext h hgrp'))
    set i := (finProdFinEquiv.symm j).2 with hidef
    set a := (finProdFinEquiv.symm j).1 with hadef
    set a' := (finProdFinEquiv.symm j').1 with ha'def
    have hdiff : ∀ z' : Fiv5In d k, (chartG lam l σ ρ pr z' t j).1 - (chartG lam l σ ρ pr z' t j').1 =
        (chartW lam σ ρ pr z' i t a).1 - (chartW lam σ ρ pr z' i t a').1 := by
      intro z'
      show chartC l ρ z' i + t • chartP ρ z' i + (chartW lam σ ρ pr z' i t a).1 -
        (chartC l ρ z' (finProdFinEquiv.symm j').2 + t • chartP ρ z' (finProdFinEquiv.symm j').2 +
          (chartW lam σ ρ pr z' (finProdFinEquiv.symm j').2 t a').1) = _
      rw [hgrp']
      abel
    have hfun : (fun z' : Fiv5In d k => (chartG lam l σ ρ pr z' t j).1 - (chartG lam l σ ρ pr z' t j').1) =
        fun z' => (chartW lam σ ρ pr z' i t a).1 - (chartW lam σ ρ pr z' i t a').1 := funext hdiff
    rw [hfun, hdiff z]
    by_cases hi : i.val = 0
    · obtain ⟨c, hc, hcz⟩ : ∃ c : ℝ, |c| = 2 ∧ ∀ z' : Fiv5In d k,
          (chartW lam σ ρ pr z' i t a).1 - (chartW lam σ ρ pr z' i t a').1 = c • F1 z'.2.1 := by
        by_cases ha : a = 0
        · have ha' : ¬ a' = 0 := fun h => haa (h.trans ha.symm)
          refine ⟨2, by norm_num, fun z' => ?_⟩
          rw [hW0 i hi z' a, hW0 i hi z' a', if_pos ha, if_neg ha']
          simp only [Prod.fst_neg]
          module
        · have ha' : a' = 0 := by
            have h1 := a.isLt
            have h2 := a'.isLt
            have h3 : a.val ≠ 0 := fun h => ha (Fin.ext h)
            have h4 : a'.val ≠ a.val := fun h => haa (Fin.ext h)
            exact Fin.ext (by simp only [Fin.val_zero]; omega)
          refine ⟨-2, by norm_num, fun z' => ?_⟩
          rw [hW0 i hi z' a, hW0 i hi z' a', if_neg ha, if_pos ha']
          simp only [Prod.fst_neg]
          module
      rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1 - (chartW lam σ ρ pr z' i t a').1) =
          fun z' => c • F1 z'.2.1 from funext hcz, hcz z, norm_smul, Real.norm_eq_abs, hc]
      have hb : ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j (fun w => c • F1 w) z.2.1‖ ≤ 2 * (Cb * N ^ 2 * Y) := by
        intro j hj
        rw [iteratedFDeriv_const_smul_apply' (hF1z.of_le (by exact_mod_cast hj.trans hm2)), norm_smul,
          Real.norm_eq_abs, hc]
        exact mul_le_mul_of_nonneg_left (hF j (hj.trans hm2)).1 (by norm_num)
      refine (iter_comp_w_le (fun w => c • F1 w) hso (hF1c.const_smul c) hzs hm2 hb).trans ?_
      have h4 : 4 * Cb ≤ 2 * C' := by nlinarith [mul_nonneg hCb hY0]
      have : 0 ≤ N ^ 2 * Y := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 this]
    · rw [show (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1 - (chartW lam σ ρ pr z' i t a').1) =
          fun _ => (chartW lam σ ρ pr z i t a).1 - (chartW lam σ ρ pr z i t a').1 from
          funext fun z' => by rw [hWk i hi z' a, hWk i hi z' a'], iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  -- assembly
  set g := fun z'' : Fiv5In d k => chartG lam l σ ρ pr z'' t with hgdef
  set P1 : (j : Fin (2 * n)) → Config d (2 * n) →L[ℝ] Pos d := fun j =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => Pos d × Pos d) j) with hP1
  set P2 : (j : Fin (2 * n)) → Config d (2 * n) →L[ℝ] Pos d := fun j =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => Pos d × Pos d) j) with hP2
  have hν0 : 0 ≤ ‖ν‖ := norm_nonneg _
  refine ⟨fun j j' hjj hgrp => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · have e : (fderiv ℝ g z ν j).1 - (fderiv ℝ g z ν j').1 = (P1 j - P1 j') (fderiv ℝ g z ν) := by
      simp [hP1]
    rw [e]
    refine (clm_var1_le hg (P1 j - P1 j') ν).trans ?_
    have h := hpair j j' hjj hgrp 1 le_rfl (by norm_num)
    exact mul_le_mul_of_nonneg_right h hν0
  · have e : (fderiv ℝ (fun z' => fderiv ℝ g z' ν) z ν j).1 - (fderiv ℝ (fun z' => fderiv ℝ g z' ν) z ν j').1 =
        (P1 j - P1 j') (fderiv ℝ (fun z' => fderiv ℝ g z' ν) z ν) := by
      simp [hP1]
    rw [e]
    refine (clm_var2_le hg (P1 j - P1 j') ν).trans ?_
    have h := hpair j j' hjj hgrp 2 (by norm_num) le_rfl
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine (clm_var1_le hg (P1 j) ν).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow1 j 1 le_rfl (by norm_num)) hν0
    · refine (clm_var1_le hg (P2 j) ν).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow2 j 1 le_rfl (by norm_num)) hν0
  · refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine (clm_var2_le hg (P1 j) ν).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow1 j 2 (by norm_num) le_rfl) (by positivity)
    · refine (clm_var2_le hg (P2 j) ν).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow2 j 2 (by norm_num) le_rfl) (by positivity)

/-- **[V6-c] for one cap centre.** Uniform constants for a fixed `σ` with `‖capRef d σ‖ = 1`, monotone in `C`. -/
theorem v6c_fixed {lam : ℝ} (hlam : 0 < lam) {K' : Set (PairParam d)} (hK' : IsCompact K')
    (hdom : ∀ κ ∈ K', IsPairParamDomain 0 κ) (σ : ℝ) (hσ1 : |σ| ≤ 1) (he : ‖capRef d σ‖ = 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ C' : ℝ, C ≤ C' → ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (l : Fin n)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d), ∀ z ∈ fiv5SEc (k := k) l σ ρ pr K' R,
    ∀ ν : Fiv5In d k, ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
      (∀ j j' : Fin (2 * n), j' ≠ j → grpOf j' = grpOf j →
        ‖(fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j).1 -
            (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j').1‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ∧
        ‖(fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j).1 -
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j').1‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ^ 2) ∧
      ∀ j : Fin (2 * n),
        ‖fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j‖ ≤ C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ∧
        ‖fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j‖ ≤
          C' * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ^ 2 := by
  obtain ⟨Cb, hCb0, hCb⟩ := psiQ_iter_bound (H := 1000) hlam (by norm_num) hK' hdom (capRef d σ) he
  obtain ⟨cw, Cw, -, hCw⟩ := I1C2.Psi_window (H := 1000) hlam (by norm_num) hK' hdom
  refine ⟨2 + 4 * Cb * (max Cw 0 + 1), by positivity, fun C' hC' => ?_⟩
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  filter_upwards [h2n.eventually hCb, h2n.eventually hCw, eventually_ge_atTop 1] with n hN hW hn1
  intro k l ρ pr z hz ν t ht
  obtain ⟨⟨-, -, -, hb, hw, hne, hK0⟩, hc1, -, hcap⟩ := hz
  have hN1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have htt : |t| ≤ ((2 * n : ℕ) : ℝ) ^ (-(1000 : ℝ)) := abs_le.2 ht
  have hpow1 : ((2 * n : ℕ) : ℝ) ^ (-(1000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have ht1 : |t| ≤ 1 := htt.trans hpow1
  have hQ := hN σ hσ1 pr.1 pr.2.1 pr.2.2 z.2.1 hc1.le hK0 hcap t htt
  have hY : ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ ≤ max Cw 0 := by
    refine (hW _ hK0 t htt).1.trans ?_
    have hp0 : 0 ≤ ((2 * n : ℕ) : ℝ) ^ (-(1000 : ℝ)) := by positivity
    have hm0 : 0 ≤ max Cw 0 := le_max_right _ _
    calc Cw * ((2 * n : ℕ) : ℝ) ^ (-(1000 : ℝ)) ≤ max Cw 0 * ((2 * n : ℕ) : ℝ) ^ (-(1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max Cw 0 * 1 := mul_le_mul_of_nonneg_left hpow1 hm0
      _ = max Cw 0 := mul_one _
  have hPsi : ∀ w ∈ {w : Pos d | w ≠ 0 ∧ ‖w‖⁻¹ • w + capRef d σ ≠ 0},
      ContDiffAt ℝ 2 (fun w' => I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0) w :=
    fun w hw' => contDiffAt_pi.1 (contDiffAt_chartPsi lam (2 * n) σ (capRef d σ) hb pr.2.1 pr.2.2 hw'.1 hw'.2 t) 0
  refine v6c_point (F1 := fun w' => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1)
    (F2 := fun w' => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).2)
    lam l σ ρ pr ht1 (isOpen_chartQ_dom (capRef d σ)) ⟨hw, hne⟩
    (fun w hw' => (hPsi w hw').fst.contDiffWithinAt) (fun w hw' => (hPsi w hw').snd.contDiffWithinAt)
    ?_ ?_ hCb0 hN1 hQ hY hC' ν
  · intro i hi z' a
    unfold chartW
    rw [if_pos hi]
    rcases a with ⟨_ | _ | a, ha⟩
    · rw [if_pos (show (⟨0, ha⟩ : Fin 2) = 0 from Fin.ext rfl)]; rfl
    · rw [if_neg (Fin.ne_of_val_ne (by simp))]; rfl
    · omega
  · intro i hi z' a
    unfold chartW
    rw [if_neg hi, if_neg hi]

/-- **[V6-c]** (`V6cP` of FLOWCD_D_SPLIT_v2, verbatim body) eq:logcrude through the chart, uniformly on `fiv5SEc`. -/
theorem v6c_holds (d : ℕ) :
  ∀ {lam : ℝ}, 0 < lam → ∀ {K' : Set (PairParam d)}, IsCompact K' → (∀ κ ∈ K', IsPairParamDomain 0 κ) →
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d), ∀ z ∈ fiv5SEc (k := k) l σ ρ pr K' R,
    ∀ ν : Fiv5In d k, ∀ t ∈ Icc (-stepH 1000 (2 * n)) (stepH 1000 (2 * n)),
      (∀ j j' : Fin (2 * n), j' ≠ j → grpOf j' = grpOf j →
        ‖(fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j).1 -
            (fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j').1‖ ≤
          C * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ∧
        ‖(fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j).1 -
            (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j').1‖ ≤
          C * ((2 * n : ℕ) : ℝ) ^ 2 * ‖(chartG lam l σ ρ pr z t j).1 - (chartG lam l σ ρ pr z t j').1‖ * ‖ν‖ ^ 2) ∧
      ∀ j : Fin (2 * n),
        ‖fderiv ℝ (fun z' => chartG lam l σ ρ pr z' t) z ν j‖ ≤ C * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ∧
        ‖fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' t) z' ν) z ν j‖ ≤
          C * ((2 * n : ℕ) : ℝ) ^ 2 * ‖ν‖ ^ 2 := by
  intro lam hlam K' hK' hdom R
  by_cases hd : 2 ≤ d
  · obtain ⟨C₁, hC₁, h₁⟩ := v6c_fixed hlam hK' hdom 1 (by norm_num) (KineticRiesz.Impl.LaneVA.norm_capRef hd 1) R
    obtain ⟨C₂, hC₂, h₂⟩ := v6c_fixed hlam hK' hdom (-1) (by norm_num) (KineticRiesz.Impl.LaneVA.norm_capRef hd (-1)) R
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
    filter_upwards [h₁ (max C₁ C₂) (le_max_left _ _), h₂ (max C₁ C₂) (le_max_right _ _)] with n hn₁ hn₂
    intro k l σ hσ ρ pr z hz ν t ht
    rcases hσ with rfl | rfl
    · exact hn₁ l ρ pr z hz ν t ht
    · exact hn₂ l ρ pr z hz ν t ht
  · refine ⟨0, le_rfl, Filter.Eventually.of_forall fun n => ?_⟩
    intro k l σ hσ ρ pr z hz
    exfalso
    obtain ⟨⟨-, -, -, -, hw, -, -⟩, -, -, hcap⟩ := hz
    have h0 : capRef d σ = 0 := by simp [capRef, hd]
    rw [h0, sub_zero, norm_inv_smul_self hw] at hcap
    norm_num at hcap

end KineticRiesz.Impl.LaneV.FlowCDSplit
