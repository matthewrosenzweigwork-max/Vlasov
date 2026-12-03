import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Glassey.Classical.Characteristics

/-!
# `acceptance_prep`, regularity part (the corresponding source passage, the corresponding source passage)

* `exists_smooth_excessCut`: the source's smooth `η` (the corresponding source passage) exists:
  `η(s) = ∫_L^s θ(r - L) dr` with a smooth transition `θ` is `C^∞` and `(s-L-1)_+ ≤ η ≤ (s-L)_+`.
* `contDiff_acceptFactor`: the acceptance factor (with the diagonals handled explicitly,
  advisory A7) is `C¹` on `(ℝ³)^N`: off the diagonals it is `χ(U/R)` with `U` smooth there, and
  near every diagonal point it vanishes identically, since `U ≥ η(S_i) ≥ S_i - L - 1` and
  `S_i ≥ N⁻¹ |x_i - x_j|⁻¹` blow up.
* `prepared_density_C1c`: `G_N⁰ = p⁻¹ f₀^{⊗N} · acceptFactor` belongs to `C¹_c` (the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep

/-- **The smooth excess cut of the corresponding source passage exists.** -/
theorem exists_smooth_excessCut (L : ℝ) :
    ∃ η : ℝ → ℝ, IsExcessCut η L ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η := by
  set θ : ℝ → ℝ := fun r => Real.smoothTransition (r - L) with hθ
  have hθc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
  have hθcont : Continuous θ := hθc.continuous
  set η : ℝ → ℝ := fun s => ∫ r in L..s, θ r with hη
  have hderiv : ∀ s, HasDerivAt η (θ s) s := fun s =>
    (hθcont.integral_hasStrictDerivAt L s).hasDerivAt
  have hdη : deriv η = θ := funext fun s => (hderiv s).deriv
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η :=
    contDiff_infty_iff_deriv.2 ⟨fun s => (hderiv s).differentiableAt, by rw [hdη]; exact hθc⟩
  have hθ0 : ∀ r, 0 ≤ θ r := fun r => Real.smoothTransition.nonneg _
  have hθ1 : ∀ r, θ r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hθz : ∀ r, r ≤ L → θ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθo : ∀ r, L + 1 ≤ r → θ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hint : ∀ a b, IntervalIntegrable θ MeasureTheory.volume a b := fun a b =>
    hθcont.intervalIntegrable a b
  have hneg : ∀ s, s ≤ L → η s = 0 := by
    intro s hs
    simp only [hη]
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => by
      rw [uIcc_of_le hs] at hr; exact hθz r hr.2)]
    simp
  refine ⟨η, ⟨hsmooth.of_le (by exact_mod_cast le_top), fun s => ?_, fun s => ?_⟩, hsmooth⟩
  · rcases le_total s L with h | h
    · rw [hneg s h]; exact le_of_eq (max_eq_right (by linarith))
    · refine max_le ?_ (intervalIntegral.integral_nonneg h fun r _ => hθ0 r)
      rcases le_total s (L + 1) with h' | h'
      · have : 0 ≤ η s := intervalIntegral.integral_nonneg h fun r _ => hθ0 r
        linarith
      · simp only [hη]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint L (L + 1)) (hint (L + 1) s)]
        have h1 : 0 ≤ ∫ r in L..L + 1, θ r := intervalIntegral.integral_nonneg (by linarith)
          fun r _ => hθ0 r
        have h2 : ∫ r in L + 1..s, θ r = s - (L + 1) := by
          rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun r hr => by
            rw [uIcc_of_le h'] at hr; exact hθo r hr.1)]
          simp
        linarith
  · rcases le_total s L with h | h
    · rw [hneg s h]; exact le_max_right _ _
    · refine le_max_of_le_left ?_
      have : ∫ r in L..s, θ r ≤ ∫ r in L..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on h (hint L s) intervalIntegrable_const fun r _ => hθ1 r
      simpa using this

variable {χ η : ℝ → ℝ} {L R : ℝ} {N : ℕ}

theorem isOpen_offDiag : IsOpen {x : Fin N → Space | OffDiag x} := by
  have e : {x : Fin N → Space | OffDiag x} =
      ⋂ i ∈ (Finset.univ : Finset (Fin N)), ⋂ j ∈ (Finset.univ.erase i), {x | x i ≠ x j} := by
    ext x
    simp only [mem_setOf_eq, OffDiag, mem_iInter, Finset.mem_univ, Finset.mem_erase,
      true_implies]
    exact ⟨fun h i j hj => h i j hj.1.symm, fun h i j hij => h i j ⟨hij.symm, trivial⟩⟩
  rw [e]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
  exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem contDiffAt_excessU (hη : IsExcessCut η L) {x : Fin N → Space} (hx : OffDiag x) :
    ContDiffAt ℝ 1 (excessU η N) x := by
  unfold excessU tagPotential coulombPotential
  refine ContDiffAt.sum fun i _ => ?_
  refine hη.contDiff.contDiffAt.comp x (contDiffAt_const.mul (ContDiffAt.sum fun j hj => ?_))
  have hij : x i - x j ≠ 0 := sub_ne_zero.2 (hx i j (Finset.ne_of_mem_erase hj).symm)
  have hlin : ContDiff ℝ 1 fun y : Fin N → Space => y i - y j :=
    (contDiff_apply ℝ Space i).sub (contDiff_apply ℝ Space j)
  exact ((contDiffAt_norm ℝ hij).comp x hlin.contDiffAt).inv (norm_ne_zero_iff.2 hij)

/-- **The acceptance factor is `C¹`** (the corresponding source passage; diagonals handled explicitly, advisory A7). -/
theorem contDiff_acceptFactor (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) : ContDiff ℝ 1 (acceptFactor χ η R N) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : OffDiag x
  · have h1 : ContDiffAt ℝ 1 (fun y => χ (excessU η N y / R)) x :=
      hχ.contDiff.contDiffAt.comp x ((contDiffAt_excessU hη hx).div_const R)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_offDiag.mem_nhds hx] with y hy
    simp only [acceptFactor, if_pos (show OffDiag y from hy)]
  · -- a diagonal point: the factor vanishes nearby
    unfold OffDiag at hx
    push_neg at hx
    obtain ⟨i, j, hij, hxij⟩ := hx
    set r := 1 / (N * (2 * R + L + 2)) with hr
    have hr0 : 0 < r := by positivity
    have hnhds : {y : Fin N → Space | ‖y i - y j‖ < r} ∈ 𝓝 x := by
      refine IsOpen.mem_nhds (isOpen_lt ((continuous_apply i).sub (continuous_apply j)).norm
        continuous_const) ?_
      simp only [mem_setOf_eq, hxij, sub_self, norm_zero]; exact hr0
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    replace hy : ‖y i - y j‖ < r := hy
    unfold acceptFactor
    split_ifs with hyd
    · have hne : y i - y j ≠ 0 := sub_ne_zero.2 (hyd i j hij)
      have hpos : 0 < ‖y i - y j‖ := norm_pos_iff.2 hne
      -- `S_i ≥ N⁻¹ ‖y_i - y_j‖⁻¹ > 2R + L + 2`
      have hS : (N : ℝ)⁻¹ * coulombPotential (y i - y j) ≤ tagPotential N y i := by
        unfold tagPotential
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.single_le_sum (f := fun j => coulombPotential (y i - y j))
          (fun k _ => coulombPotential_nonneg _) (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)
      have hbig : 2 * R + L + 2 < (N : ℝ)⁻¹ * coulombPotential (y i - y j) := by
        unfold coulombPotential
        rw [← mul_inv, lt_inv_comm₀ (by positivity) (by positivity)]
        calc (N : ℝ) * ‖y i - y j‖ < N * r := by gcongr
          _ = (2 * R + L + 2)⁻¹ := by rw [hr]; field_simp
      have hU : η (tagPotential N y i) ≤ excessU η N y :=
        Finset.single_le_sum (f := fun k => η (tagPotential N y k))
          (fun k _ => (le_max_right _ _).trans (hη.lower _)) (Finset.mem_univ i)
      have hη' := (le_max_left _ _).trans (hη.lower (tagPotential N y i))
      have h2 : 2 ≤ excessU η N y / R := by
        rw [le_div_iff₀ hR]; linarith
      exact hχ.eq_zero _ h2
    · rfl

/-- **`G_N⁰ ∈ C¹_c`** (the corresponding source passage): the prepared initial density
`G_N⁰(z) = p⁻¹ f₀^{⊗N}(z) · acceptFactor(x(z))` is `C¹` with compact support, for every
normalizing constant `p`. -/
theorem prepared_density_C1c {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) (p : ℝ) :
    ContDiff ℝ 1 (fun z : Fin N → Phase =>
        p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) ∧
      HasCompactSupport (fun z : Fin N → Phase =>
        p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  have hprod : ContDiff ℝ 1 (fun z : Fin N → Phase => ∏ i, f₀ (z i)) :=
    contDiff_prod fun i _ => hf₀.2.1.comp (contDiff_apply ℝ Phase i)
  have hpos : ContDiff ℝ 1 (fun z : Fin N → Phase => fun i => (z i).pos) :=
    contDiff_pi.2 fun i => Glassey.posL.contDiff.comp (contDiff_apply ℝ Phase i)
  refine ⟨(contDiff_const.mul hprod).mul ((contDiff_acceptFactor hη hL hχ hR hN).comp hpos), ?_⟩
  refine HasCompactSupport.intro (K := Set.pi univ fun _ => tsupport f₀)
    (isCompact_univ_pi fun _ => hf₀.2.2.1) fun z hz => ?_
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  have : f₀ (z i) = 0 := image_eq_zero_of_notMem_tsupport hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
  simp

end TerminalFieldCoulomb.Hierarchy
