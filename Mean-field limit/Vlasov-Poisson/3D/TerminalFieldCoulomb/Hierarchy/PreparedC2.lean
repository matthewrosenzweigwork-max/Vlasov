import Mathlib
import TerminalFieldCoulomb.Hierarchy.PreparedSymm
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists

/-!
# The prepared density is `C²_c` for smooth cuts (advisory A40; the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage)

The source takes `η` (the corresponding source passage), `χ` (the corresponding source passage) and the mollified `f_{0,j}` (the corresponding source passage) smooth.  The structures
`IsExcessCut`/`IsAcceptCut`/`IsAdmissibleDatum` only record `C¹`, which is what
`prepared_density_C1c` uses.  Here, for cuts and a datum that are additionally `C²` (smooth
witnesses: `exists_smooth_excessCut`, `isAcceptCut_smooth`), the acceptance factor and the
prepared density are `C²`, still with compact support, in both the carrier `Fin N → Phase` and the
phase-space coordinates `PS N`.  Nothing is assumed beyond the source's smoothness.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {χ η : ℝ → ℝ} {L R : ℝ} {N : ℕ}

theorem contDiffAt_two_excessU (hη2 : ContDiff ℝ 2 η) {x : Fin N → Space} (hx : OffDiag x) :
    ContDiffAt ℝ 2 (excessU η N) x := by
  unfold excessU tagPotential coulombPotential
  refine ContDiffAt.sum fun i _ => ?_
  refine hη2.contDiffAt.comp x (contDiffAt_const.mul (ContDiffAt.sum fun j hj => ?_))
  have hij : x i - x j ≠ 0 := sub_ne_zero.2 (hx i j (Finset.ne_of_mem_erase hj).symm)
  have hlin : ContDiff ℝ 2 fun y : Fin N → Space => y i - y j :=
    (contDiff_apply ℝ Space i).sub (contDiff_apply ℝ Space j)
  exact ((contDiffAt_norm ℝ hij).comp x hlin.contDiffAt).inv (norm_ne_zero_iff.2 hij)

/-- **The acceptance factor is `C²` for `C²` cuts** (the corresponding source passage, the corresponding source passage). -/
theorem contDiff_two_acceptFactor (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) :
    ContDiff ℝ 2 (acceptFactor χ η R N) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : OffDiag x
  · have h1 : ContDiffAt ℝ 2 (fun y => χ (excessU η N y / R)) x :=
      hχ2.contDiffAt.comp x ((contDiffAt_two_excessU hη2 hx).div_const R)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_offDiag.mem_nhds hx] with y hy
    simp only [acceptFactor, if_pos (show OffDiag y from hy)]
  · unfold OffDiag at hx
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

variable {p : ℝ} {f₀ : Phase → ℝ}

/-- **`G_N⁰ ∈ C²_c`** on `Fin N → Phase` for `C²` cuts and a `C²` datum (the corresponding source passage). -/
theorem prepared_density_C2c (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) (p : ℝ) :
    ContDiff ℝ 2 (fun z : Fin N → Phase =>
        p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) ∧
      HasCompactSupport (fun z : Fin N → Phase =>
        p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  have hprod : ContDiff ℝ 2 (fun z : Fin N → Phase => ∏ i, f₀ (z i)) :=
    contDiff_prod fun i _ => hf₀2.comp (contDiff_apply ℝ Phase i)
  have hpos : ContDiff ℝ 2 (fun z : Fin N → Phase => fun i => (z i).pos) :=
    contDiff_pi.2 fun i => Glassey.posL.contDiff.comp (contDiff_apply ℝ Phase i)
  refine ⟨(contDiff_const.mul hprod).mul
    ((contDiff_two_acceptFactor hη hη2 hL hχ hχ2 hR hN).comp hpos), ?_⟩
  exact (prepared_density_C1c hf₀ hη hL hχ hR hN p).2

/-- **`preparedDensityPS ∈ C²_c`** in the phase-space coordinates `PS N` (the hypothesis `hG₀`,
`hG₀s` of `zetaAux_density_C2`; A40). -/
theorem preparedDensityPS_C2c (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) (p : ℝ) :
    ContDiff ℝ 2 (preparedDensityPS (N := N) χ η R p f₀) ∧
      HasCompactSupport (preparedDensityPS (N := N) χ η R p f₀) := by
  obtain ⟨hc, hs⟩ := prepared_density_C2c hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN p
  have hl : ContDiff ℝ 2 fun y : PS N => fun i => phase (y.1 i) (y.2 i) := by
    refine contDiff_pi.2 fun i => ?_
    have : (fun y : PS N => phase (y.1 i) (y.2 i)) =
        fun y => phaseL ((y.1 i), (y.2 i)) := rfl
    rw [this]
    exact phaseL.contDiff.comp
      (((contDiff_apply ℝ Space i).comp contDiff_fst).prodMk
        ((contDiff_apply ℝ Space i).comp contDiff_snd))
  refine ⟨hc.comp hl, ?_⟩
  have hS0 : IsCompact (phaseL ⁻¹' tsupport f₀) :=
    phaseL.toHomeomorph.isClosedEmbedding.isCompact_preimage hf₀.2.2.1
  have hKc : IsCompact (((fun z : Fin N → Space × Space => (fun i => (z i).1, fun i => (z i).2)))
      '' Set.pi univ fun _ => phaseL ⁻¹' tsupport f₀) :=
    (isCompact_univ_pi fun _ => hS0).image (by fun_prop)
  refine HasCompactSupport.intro hKc fun y hy => ?_
  by_contra hne
  apply hy
  refine ⟨fun i => (y.1 i, y.2 i), ?_, rfl⟩
  simp only [Set.mem_pi, mem_univ, true_implies]
  intro i
  by_contra hi
  apply hne
  have : f₀ (phase (y.1 i) (y.2 i)) = 0 := image_eq_zero_of_notMem_tsupport hi
  unfold preparedDensityPS
  rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
  simp

end TerminalFieldCoulomb.Hierarchy
