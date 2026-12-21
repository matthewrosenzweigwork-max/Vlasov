module

public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneH.MollKernelShift

/-!
# lem:local, node N3d (helper): Fubini swap of the Riesz kernel with a shifted integral (author H)

* `kernelJ_le`: `∫ |g_s(y)| (1 + ‖u - y‖)^{-N} dy ≤ A + B ‖u‖`, with `B = 0` for `s > 0`;
* `conv_sint_swap`: `g ⋆ (∫ h(z) G(· - P z) dz) = ∫ h(z) (g ⋆ G)(· - P z) dz` for integrable `h`, plus a
  first moment `B ‖h‖ ‖P‖` (only needed when `B ≠ 0`, i.e. `s = 0`).

Consumers: N3d-b `mollKernel_field` (`h = f₀ ∘ Ψi`, `P = fst`) and N3d-c4 `rieszFieldSmooth_mollPhase`
(`h = χ`, `P = id`).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory Filter Topology Metric
open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv

variable {d : ℕ}

theorem integral_weight_shift (N : ℝ) (u : Pos d) :
    ∫ y, (1 + ‖u - y‖) ^ (-N) = ∫ y : Pos d, (1 + ‖y‖) ^ (-N) :=
  integral_sub_left_eq_self (fun y : Pos d => (1 + ‖y‖) ^ (-N)) volume u

/-- `∫ |g_s(y)| (1 + ‖u - y‖)^{-N} dy ≤ A + B ‖u‖`, with `B = 0` when `s > 0`. -/
theorem kernelJ_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {N : ℝ}
    (hN : (d : ℝ) + 1 < N) :
    ∃ A B : ℝ, 0 ≤ B ∧ (0 < s → B = 0) ∧
      ∀ u : Pos d, ∫ y, |rieszPotential s y| * (1 + ‖u - y‖) ^ (-N) ≤ A + B * ‖u‖ := by
  have hd : 1 ≤ d := by
    rcases hs with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact_mod_cast (show (0 : ℝ) < d by linarith)
    · omega
  have hN0 : 0 ≤ N := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  have hgm := measurable_rieszPotential (d := d) s
  have hint := fun u => integrable_abs_kernel_mul_weight hd hgm hβ hc hg hN u
  by_cases hs0 : 0 < s
  · have hsd : s - 1 + 1 < d := by
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact absurd h1 hs0.ne'
    have hn := integrable_nearOne hd hsd
    refine ⟨(1 / s) * ((∫ y : Pos d, nearOne (s - 1) y) + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)), 0, le_rfl,
      fun _ => rfl, fun u => ?_⟩
    have hw := integrable_weight (d := d) (N := N) (by linarith) u
    rw [zero_mul, add_zero, ← integral_weight_shift N u, ← integral_add hn hw, ← integral_const_mul]
    refine integral_mono (hint u) ((hn.add hw).const_mul _) fun y => ?_
    have h1 := abs_rieszPotential_le_bdd hs0 y
    have hw1 := weight_le_one (d := d) hN0 (u - y)
    have hw0 := weight_nonneg (d := d) N (u - y)
    have hn0 := nearOne_nonneg (d := d) (s - 1) y
    have hs1 : 0 ≤ 1 / s := by positivity
    calc |rieszPotential s y| * (1 + ‖u - y‖) ^ (-N)
        ≤ (1 / s) * (nearOne (s - 1) y + 1) * (1 + ‖u - y‖) ^ (-N) :=
          mul_le_mul_of_nonneg_right h1 hw0
      _ = (1 / s) * (nearOne (s - 1) y * (1 + ‖u - y‖) ^ (-N) + (1 + ‖u - y‖) ^ (-N)) := by ring
      _ ≤ (1 / s) * (nearOne (s - 1) y + (1 + ‖u - y‖) ^ (-N)) := by
          gcongr
          exact mul_le_of_le_one_right hn0 hw1
  · have hn := integrable_nearOne hd hβ
    set I : ℝ := ∫ y : Pos d, (1 + ‖y‖) ^ (-(N - 1)) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun y => weight_nonneg (d := d) (N - 1) y
    refine ⟨c * ((∫ y : Pos d, nearOne β y) + I), c * I, mul_nonneg hc hI0, fun h => absurd h hs0,
      fun u => ?_⟩
    have hw := integrable_weight (d := d) (N := N - 1) (by linarith) u
    have hb : ∫ y, (c * (nearOne β y + (1 + ‖u‖) * (1 + ‖u - y‖) ^ (-(N - 1)))) =
        c * ((∫ y : Pos d, nearOne β y) + I) + c * I * ‖u‖ := by
      rw [integral_const_mul, integral_add hn (hw.const_mul _), integral_const_mul,
        integral_weight_shift (N - 1) u]
      ring
    rw [← hb]
    refine integral_mono (hint u) ((hn.add (hw.const_mul _)).const_mul _) fun y => ?_
    have hw1 := weight_le_one (d := d) hN0 (u - y)
    have hw0 := weight_nonneg (d := d) N (u - y)
    have hn0 := nearOne_nonneg (d := d) β y
    have hlin := linear_mul_weight_le N u y
    calc |rieszPotential s y| * (1 + ‖u - y‖) ^ (-N)
        ≤ c * (nearOne β y + (1 + ‖y‖)) * (1 + ‖u - y‖) ^ (-N) :=
          mul_le_mul_of_nonneg_right (hg y) hw0
      _ = c * (nearOne β y * (1 + ‖u - y‖) ^ (-N) + (1 + ‖y‖) * (1 + ‖u - y‖) ^ (-N)) := by ring
      _ ≤ c * (nearOne β y * 1 + (1 + ‖u‖) * (1 + ‖u - y‖) ^ (-(N - 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw1 hn0) hlin) hc
      _ = c * (nearOne β y + (1 + ‖u‖) * (1 + ‖u - y‖) ^ (-(N - 1))) := by ring

theorem nonneg_of_weight_bound {F : Type} [NormedAddCommGroup F] {G : Pos d → F} {C N : ℝ}
    (hC : ∀ w, ‖G w‖ ≤ C * (1 + ‖w‖) ^ (-N)) : 0 ≤ C := by
  have := (norm_nonneg _).trans (hC 0)
  simpa using this

/-- Fubini swap of the kernel convolution with a shifted integral. -/
theorem conv_sint_swap {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasureSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z] [SFinite (volume : Measure Z)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hd : 1 ≤ d) {g : Pos d → ℝ} (hgm : Measurable g) {β c N : ℝ} (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N) {A B : ℝ}
    (hB : 0 ≤ B) (hJ : ∀ u : Pos d, ∫ y, |g y| * (1 + ‖u - y‖) ^ (-N) ≤ A + B * ‖u‖)
    (P : Z →L[ℝ] Pos d) {h : Z → ℝ} (hh : Integrable h)
    (hm : Integrable (fun z => B * (‖h z‖ * ‖P z‖))) {G : Pos d → F} (hGc : Continuous G) {C : ℝ}
    (hC : ∀ w, ‖G w‖ ≤ C * (1 + ‖w‖) ^ (-N)) (x : Pos d) :
    conv g (sint h P G) x = sint h P (conv g G) x := by
  have hC0 := nonneg_of_weight_bound hC
  set Φ : Z × Pos d → F := fun p => h p.1 • (g p.2 • G (x - P p.1 - p.2)) with hΦ
  have hmeas : AEStronglyMeasurable Φ ((volume : Measure Z).prod (volume : Measure (Pos d))) := by
    refine hh.aestronglyMeasurable.comp_fst.smul ((hgm.comp measurable_snd).aestronglyMeasurable.smul ?_)
    exact (hGc.comp ((continuous_const.sub (P.continuous.comp continuous_fst)).sub
      continuous_snd)).aestronglyMeasurable
  have hin : ∀ z, Integrable (fun y => Φ (z, y)) := fun z =>
    (integrable_conv_integrand hd hgm hβ hc hg hN hGc hC (x - P z)).smul (h z)
  have hΦi : Integrable Φ ((volume : Measure Z).prod (volume : Measure (Pos d))) := by
    refine (integrable_prod_iff hmeas).2 ⟨ae_of_all _ hin, ?_⟩
    refine Integrable.mono' ((((hh.norm.const_mul (A + B * ‖x‖)).add hm).const_mul C))
      hmeas.norm.integral_prod_right' (ae_of_all _ fun z => ?_)
    have hk := integrable_abs_kernel_mul_weight hd hgm hβ hc hg hN (x - P z)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    have hpt : ∀ y, ‖Φ (z, y)‖ ≤ ‖h z‖ * C * (|g y| * (1 + ‖x - P z - y‖) ^ (-N)) := fun y => by
      simp only [hΦ, norm_smul, Real.norm_eq_abs]
      have := hC (x - P z - y)
      have h0 := abs_nonneg (h z)
      have h1 := abs_nonneg (g y)
      calc |h z| * (|g y| * ‖G (x - P z - y)‖)
          ≤ |h z| * (|g y| * (C * (1 + ‖x - P z - y‖) ^ (-N))) := by gcongr
        _ = |h z| * C * (|g y| * (1 + ‖x - P z - y‖) ^ (-N)) := by ring
    have hle := integral_mono (hin z).norm (hk.const_mul (‖h z‖ * C)) hpt
    rw [integral_const_mul] at hle
    have hJz := hJ (x - P z)
    have hnorm : ‖x - P z‖ ≤ ‖x‖ + ‖P z‖ := norm_sub_le _ _
    have hhC : 0 ≤ ‖h z‖ * C := mul_nonneg (norm_nonneg _) hC0
    calc ∫ y, ‖Φ (z, y)‖ ≤ ‖h z‖ * C * (A + B * ‖x - P z‖) :=
          hle.trans (mul_le_mul_of_nonneg_left hJz hhC)
      _ ≤ ‖h z‖ * C * (A + B * (‖x‖ + ‖P z‖)) := by gcongr
      _ = C * ((A + B * ‖x‖) * ‖h z‖ + B * (‖h z‖ * ‖P z‖)) := by ring
  have hsw := integral_integral_swap (f := fun z y => Φ (z, y)) hΦi
  have hL : conv g (sint h P G) x = ∫ y, ∫ z, Φ (z, y) := by
    unfold conv sint
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hΦ]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [smul_comm, sub_right_comm]
  have hR : sint h P (conv g G) x = ∫ z, ∫ y, Φ (z, y) := by
    unfold conv sint
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hΦ]
    rw [← integral_smul]
  rw [hL, hR, hsw]

end KineticRiesz.Impl.LaneH.MollKernel
