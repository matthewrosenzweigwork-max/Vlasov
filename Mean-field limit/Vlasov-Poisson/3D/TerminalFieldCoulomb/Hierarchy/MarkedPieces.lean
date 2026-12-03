import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedSymm

/-!
# Continuity, bounds and omitted-label pairings of the pieces of the marked generator
(`cmp_marked_eq`, the corresponding source passage)

Helper layer for `MarkedEq`: each of the six pieces of `genDrift_markedTest_split` is continuous
and bounded at a fixed time `s ∈ [0, T]`, so it can be integrated against `G_N(s)` and moved to
the retained variables by `integral_clm_retProj` / `integral_mul_retProj`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory Metric
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- The retained velocity embedding `X ↦ (0, …, (0, X), …, 0)` (slot `i`), so that
`fderiv φ Z (vIn i X) = ∇_{vᵢ} φ(Z) · X`. -/
noncomputable def vIn (i : Fin k) : Space →L[ℝ] (Fin k → Phase1) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin k => Phase1) i).comp
    (ContinuousLinearMap.inr ℝ Space Space)

@[simp] theorem vIn_apply (i : Fin k) (X : Space) : vIn i X = Pi.single i ((0 : Space), X) := rfl

section Slices

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {T s : ℝ} {f : ℝ → E' → ℝ}

theorem isC12On_continuous_slice (hf : HRS.IsC12On T univ f) (hs : s ∈ Icc 0 T) :
    Continuous (f s) :=
  continuous_iff_continuousAt.2 fun Z => (hf.hasFDerivAt s hs Z trivial).continuousAt

theorem isC12On_continuous_fderiv_slice (hf : HRS.IsC12On T univ f) (hs : s ∈ Icc 0 T) :
    Continuous (fderiv ℝ (f s)) :=
  continuous_iff_continuousAt.2 fun Z => (hf.hasFDerivAt_fderiv s hs Z trivial).continuousAt

theorem isC12On_continuous_fderiv₂_slice (hf : HRS.IsC12On T univ f) (hs : s ∈ Icc 0 T) :
    Continuous (fderiv ℝ (fderiv ℝ (f s))) :=
  hf.cont_fderiv₂.comp_continuous (Continuous.prodMk_right s) fun _ => ⟨hs, trivial⟩

theorem isC12On_continuous_derivWithin_slice (hf : HRS.IsC12On T univ f) (hs : s ∈ Icc 0 T) :
    Continuous fun Z => derivWithin (fun r => f r Z) (Icc 0 T) s :=
  hf.cont_deriv.comp_continuous (Continuous.prodMk_right s) fun _ => ⟨hs, trivial⟩

end Slices

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ} {s : ℝ}

theorem continuous_kLoc (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) :
    Continuous (kLoc ψ ζ a) :=
  (hψ.contDiff_kernelSmooth hζ).continuous.sub (hψ.contDiff_kernelSmooth ha).continuous

theorem exists_bound_kLoc (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖kLoc ψ ζ a z‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_kernelSmooth_zero
  have hk : ∀ c : ℝ, 0 < c → ∀ z, ‖kernelSmooth ψ c z‖ ≤ C * (c ^ 2)⁻¹ := fun c hc z =>
    (hC c hc z).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hc.le (le_max_right _ _) 2)) hC0)
  exact ⟨C * (ζ ^ 2)⁻¹ + C * (a ^ 2)⁻¹, by positivity, fun z =>
    (norm_sub_le _ _).trans (add_le_add (hk ζ hζ z) (hk a ha z))⟩

theorem norm_smul_sum_kLoc_le {K : ℝ} (hK : ∀ z, ‖kLoc ψ ζ a z‖ ≤ K) (c : ℝ) {ι : Type*}
    (S : Finset ι) (u : ι → Space) :
    ‖c • ∑ j ∈ S, kLoc ψ ζ a (u j)‖ ≤ |c| * (S.card * K) := by
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ S, ‖kLoc ψ ζ a (u j)‖ ≤ ∑ _j ∈ S, K := Finset.sum_le_sum fun j _ => hK _
    _ = S.card * K := by simp

theorem continuous_omPair (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (i : Fin k) :
    Continuous (omPair (m := m) ψ ζ a i) := by
  have hK := continuous_kLoc hψ hζ ha
  unfold omPair
  fun_prop

theorem continuous_markRet (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (j : Fin m) :
    Continuous (markRet (k := k) ψ ζ a j) := by
  have hK := continuous_kLoc hψ hζ ha
  unfold markRet
  fun_prop

theorem continuous_markOm (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (j : Fin m) :
    Continuous (markOm (k := k) ψ ζ a j) := by
  have hK := continuous_kLoc hψ hζ ha
  unfold markOm
  fun_prop

theorem continuous_clipTerm_slice (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (s : ℝ)
    {N : ℕ} (i : Fin N) : Continuous fun y : PS N => clipTerm ψ ξ a b E N s y.1 i := by
  have hAc : Continuous fun y : PS N => empSmoothField ψ a N y.1 (y.1 i) :=
    (continuous_apply i).comp ((contDiff_empSmoothField hψ ha (n := 0) N).continuous.comp continuous_fst)
  have hEc : Continuous fun y : PS N => E s (y.1 i) :=
    hE.comp ((continuous_const (y := s)).prodMk ((continuous_apply i).comp continuous_fst))
  exact continuous_clip hξ hb hbpos continuous_const (hAc.sub hEc)

/-- The marks' product `∏_j w(s, z_{k+j})`. -/
theorem continuous_markProd (hs : s ∈ Icc 0 T) (hw : HRS.IsC12On T univ w) (S : Finset (Fin m)) :
    Continuous fun y : PS (k + m) => ∏ j ∈ S, w s (omProj k m j y) :=
  continuous_finsetProd _ fun j _ => (isC12On_continuous_slice hw hs).comp (omProj k m j).continuous

/-- The omitted-label sums `∑_j ∇_u w(z_j) · X_j ∏_{l ≠ j} w(z_l)` are continuous and bounded. -/
theorem omSum_cont_bound (hs : s ∈ Icc 0 T) (hw : HRS.IsC12On T univ w) {B : ℝ} (hB : 1 ≤ B)
    (hwB : ∀ z, |w s z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) {X : Fin m → PS (k + m) → Space}
    (hX : ∀ j, Continuous (X j)) {cX : ℝ} (hXc : ∀ j y, ‖X j y‖ ≤ cX) :
    Continuous (fun y : PS (k + m) => ∑ j, fderiv ℝ (w s) (omProj k m j y) ((0 : Space), X j y) *
        ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)) ∧
      ∀ y, |∑ j, fderiv ℝ (w s) (omProj k m j y) ((0 : Space), X j y) *
        ∏ l ∈ Finset.univ.erase j, w s (omProj k m l y)| ≤ m * (B * cX * B ^ m) := by
  refine ⟨continuous_finsetSum _ fun j _ => ?_, fun y => ?_⟩
  · refine Continuous.mul ?_ (continuous_markProd hs hw _)
    exact isBoundedBilinearMap_apply.continuous.comp
      (((isC12On_continuous_fderiv_slice hw hs).comp (omProj k m j).continuous).prodMk
        (continuous_const.prodMk (hX j)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin m, B * cX * B ^ m := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          have hB0 : 0 ≤ B := zero_le_one.trans hB
          refine mul_le_mul ?_ (abs_prod_omProj_le hB hwB _ y) (abs_nonneg _) (by
            have := (norm_nonneg _).trans (hXc j y); positivity)
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
          rw [Prod.norm_def, norm_zero]
          exact max_le ((norm_nonneg _).trans (hXc j y)) (hXc j y)
      _ = m * (B * cX * B ^ m) := by simp

/-- `retGen φ(s, ·)` is continuous and bounded. -/
theorem retGen_cont_bound (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E)) (N : ℕ) (hφ : HRS.IsC12On T univ φ) {ρ : ℝ}
    (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (retGen T ν φ ψ ζ a N E s) ∧ ∃ c, ∀ Z, |retGen T ν φ ψ ζ a N E s Z| ≤ c := by
  have hF : Continuous (retField (k := k) ψ ζ a N E s) := by
    refine continuous_pi fun i => ?_
    unfold retField
    refine Continuous.prodMk (by fun_prop) ?_
    have hK := continuous_kLoc hψ hζ ha
    refine (hE.comp ((continuous_const (y := s)).prodMk (by fun_prop))).add ?_
    fun_prop
  have hc : Continuous (retGen T ν φ ψ ζ a N E s) := by
    unfold retGen
    refine ((isC12On_continuous_derivWithin_slice hφ hs).add
      (isBoundedBilinearMap_apply.continuous.comp
        ((isC12On_continuous_fderiv_slice hφ hs).prodMk hF))).add (continuous_const.mul ?_)
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_
    have h2 := isC12On_continuous_fderiv₂_slice hφ hs
    fun_prop
  refine ⟨hc, ?_⟩
  obtain ⟨c, hc'⟩ := (isCompact_closedBall (0 : Fin k → Phase1) ρ).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max c 0, fun Z => ?_⟩
  by_cases hZ : ρ < ‖Z‖
  · have : retGen T ν φ ψ ζ a N E s Z = 0 := by
      unfold retGen
      rw [derivWithin_eq_zero_of_vanish hφρ hZ hs, fderiv_eq_zero_of_vanish (hφρ s hs) hZ,
        fderiv_fderiv_eq_zero_of_vanish (hφρ s hs) hZ]
      simp
    rw [this, abs_zero]; exact le_max_right _ _
  · exact ((hc' Z (by rw [mem_closedBall, dist_zero_right]; linarith)).trans (le_max_left _ _))

/-- **Moving a retained-test pairing to `H_k`-type fluxes.** -/
theorem integral_mul_sum_clm {G Q : PS (k + m) → ℝ} (hG : Integrable G) (hQ : Continuous Q)
    {cQ : ℝ} (hQc : ∀ y, |Q y| ≤ cQ) {L : Fin k → (Fin k → Phase1) → Space →L[ℝ] ℝ}
    (hL : ∀ i, Continuous (L i)) {cL : ℝ} (hLc : ∀ i Z, ‖L i Z‖ ≤ cL)
    {X : Fin k → PS (k + m) → Space} (hX : ∀ i, Continuous (X i)) {cX : ℝ}
    (hXc : ∀ i y, ‖X i y‖ ≤ cX) :
    ∫ y, G y * (Q y * ∑ i, L i (retProj k m y) (X i y)) =
      ∑ i, ∫ Z, L i Z (omInt k m (fun y => (G y * Q y) • X i y) Z) := by
  have hGQ : Integrable fun y => G y * Q y :=
    hG.mul_bdd hQ.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hQc y)
  have hgi : ∀ i, Integrable fun y => (G y * Q y) • X i y := fun i =>
    hGQ.smul_bdd cX (hX i).aestronglyMeasurable (ae_of_all _ (hXc i))
  have hLi : ∀ i, Integrable fun y => L i (retProj k m y) ((G y * Q y) • X i y) := fun i => by
    refine ((hgi i).norm.const_mul cL).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        ((hL i).comp (retProj k m).continuous).aestronglyMeasurable (hgi i).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hLc i _) (norm_nonneg _))
  calc ∫ y, G y * (Q y * ∑ i, L i (retProj k m y) (X i y)) =
        ∫ y, ∑ i, L i (retProj k m y) ((G y * Q y) • X i y) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∫ y, L i (retProj k m y) ((G y * Q y) • X i y) :=
          integral_finsetSum _ fun i _ => hLi i
    _ = _ := Finset.sum_congr rfl fun i _ => integral_clm_retProj (hgi i) (hL i) (hLc i)

/-- Scalar form: `∫ G (φ ∘ Z_k) R = ∫ φ omInt(G R)`. -/
theorem integral_mul_mul_retProj {G R : PS (k + m) → ℝ} (hG : Integrable G) (hR : Continuous R)
    {cR : ℝ} (hRc : ∀ y, |R y| ≤ cR) {g : (Fin k → Phase1) → ℝ} (hg : Continuous g) {c : ℝ}
    (hgc : ∀ Z, |g Z| ≤ c) :
    ∫ y, G y * (g (retProj k m y) * R y) = ∫ Z, g Z * omInt k m (fun y => G y * R y) Z := by
  have hGR : Integrable fun y => G y * R y :=
    hG.mul_bdd hR.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hRc y)
  rw [← integral_mul_retProj hGR hg hgc]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only; ring)

end TerminalFieldCoulomb.Hierarchy
