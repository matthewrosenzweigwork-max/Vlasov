module

public import KineticRiesz.Impl.LaneA.LocalUniqInner

/-! # Lane H checked helper: rem:stability node RS5, fork step F2 (inner bound for the perturbed Duhamel integrand)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b fork of A's uniqueness contraction).
Source: rem:stability l.9859-9868; route PRD-H-R14b (quantitative fork of lane A's L8 contraction).
Provenance: `inner_bound_pert` is A's `inner_bound` (staged LaneA.LocalUniqInner) with ONE change: the flow field `Fl`
(characteristics `Y' = (v, Fl)`; A's flow lemmas `w_hyps`, `cg_bound` applied with `κ := 1`) is separate from the field `Fg`
in the integrand (`Fg u = F[g u]`). For a perturbed solution `Fl = κ F[g] + X`, which is not of A's form `κ • F[g]`
(in particular for `κ = 0`). `x_term_bound` bounds the external-field part `∫ Df_u(Z)(0, X)` by `cg_bound`;
`integrable_dp_apply` gives integrability of both parts (continuity and the pointwise bound `dp_bound`), so that the
contraction step F3 can split the `v`-integral.
`eq:regularavg` enters only as A's binder `hC3` (discharged downstream from lane D's staged `RegularAvg.lemLocal_L3`, as in
A's `LocalUniq.forward_step`). Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

theorem flow_eq_one {Fl : ℝ → Pos d → Pos d} {Y : ℝ → Phase d → Phase d}
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d)) :
    ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, (1 : ℝ) • Fl u (Y u z).1) : Phase d) := by
  simpa only [one_smul] using hYeq

/-- F2a. A's `inner_bound` with the flow field `Fl` separate from the integrand field `Fg`. -/
theorem inner_bound_pert {s κ σ BF C Kdec C3 P u t : ℝ} {g f : ℝ → Phase d → ℝ}
    {Fl Fg F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hC3 : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ (2 * (|(1 : ℝ)| * BF) * C ^ 4) * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C3 * (1 + τ ^ (-σ)) * Mamp * B)
    (hF : IsJC Fl) (hFeq : Fg u = rieszFieldSmooth s (g u)) (hF'eq : F' u = rieszFieldSmooth s (f u))
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (Fl σ) x‖ ≤ BF)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hut : u < t) (h1 : t - u ≤ 1) (hC : 1 ≤ C)
    (hsmall : BF * C ^ 3 * (t - u) ≤ 1 / 2)
    (hYb : ∀ σ ∈ Icc u t, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hf's : ContDiff ℝ ∞ (f u)) (hDp : fderiv ℝ (f u) = Dp u)
    (hKdec : ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hK0 : 0 ≤ Kdec)
    (hd1 : Differentiable ℝ (spatialDensity (g u))) (hd2 : Differentiable ℝ (spatialDensity (f u)))
    (hi1 : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity (g u)) (p - y)))
    (hi2 : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f u)) (p - y)))
    (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => spatialDensity (g u) y - spatialDensity (f u) y))
    (hρd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
      ‖iteratedFDeriv ℝ k (fun y => spatialDensity (g u) y - spatialDensity (f u) y) x‖ ≤ C')
    (hP : 0 ≤ P)
    (hS : ∀ y, |spatialDensity (g u) y - spatialDensity (f u) y| ≤
      P * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) (x : Pos d) :
    |∫ v, Dp u (Y u (Yi t (x, v))) (0, κ • (Fg u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1))|
      ≤ |κ| * (C3 * (1 + (t - u) ^ (-σ)) *
        (‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ *
          (Kdec * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1))) *
          (1 + C * C)) *
        (P * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))))) := by
  have hYeq1 := flow_eq_one hYeq
  have hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2) := hF.continuous
  have hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF := fun σ x => by
    have := hFb σ x 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
  have hsmall1 : |(1 : ℝ)| * BF * C ^ 3 * (t - u) ≤ 1 / 2 := by rwa [abs_one, one_mul]
  obtain ⟨hwc, hw1, hw2⟩ := w_hyps hF hYJ hYi hYeq1 hinv hut h1 hC hsmall1 hFb hYb hYib x
  -- the amplitude
  have hZ : ContDiff ℝ ∞ (fun v => Y u (Yi t (x, v))) :=
    (hYJ.1 u).comp ((hYi t).comp (contDiff_const.prodMk contDiff_id))
  have hD : ∀ v, ‖fderiv ℝ (fun v => Y u (Yi t (x, v))) v‖ ≤ C * C := fun v => by
    have hψ : ContDiff ℝ ∞ (fun v : Pos d => Yi t (x, v)) :=
      (hYi t).comp (contDiff_const.prodMk contDiff_id)
    have e := ((hYJ.1 u).differentiable (by simp) (Yi t (x, v))).hasFDerivAt.comp v
      (hψ.differentiable (by simp) v).hasFDerivAt
    rw [show (fun v => Y u (Yi t (x, v))) = Y u ∘ (fun v : Pos d => Yi t (x, v)) from rfl, e.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
      (by linarith))
    · have := hYb u ⟨le_rfl, hut.le⟩ (Yi t (x, v)) 1 le_rfl (by norm_num)
      rwa [norm_iteratedFDeriv_one] at this
    · have := (norm_iteratedFDeriv_slice_le (hYi t) x 1 v).trans (hYib (x, v) 1 le_rfl (by norm_num))
      rwa [norm_iteratedFDeriv_one] at this
  have hCg := fun v j (_ : 1 ≤ j) (hj : j ≤ 2) =>
    cg_bound hFc hYJ.continuous hYeq1 hinv hB0 hKdec hK0 hut.le h1 x v j hj
  have hA := amp_bound hf's hZ hD hCg
  dsimp only at hA
  obtain ⟨hac, hinner, hnorm⟩ := hA
  -- the density difference
  set ρ : Pos d → ℝ := fun y => spatialDensity (g u) y - spatialDensity (f u) y with hρdef
  set Kω : ℝ := ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1)) with hKω
  have hKω0 : 0 ≤ Kω := integral_nonneg fun y => vweight_nonneg y
  have hB1 : ∀ y, |ρ y| ≤ P * (1 + Kω) := fun y =>
    (hS y).trans ((mul_le_of_le_one_right hP (vweight_le_one y)).trans
      (le_mul_of_one_le_right hP (by linarith)))
  have hB2 : ∫ y, |ρ y| ≤ P * (1 + Kω) := by
    have hle : ∫ y, |ρ y| ≤ ∫ y, P * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) :=
      integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
        (KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight.const_mul P)
        (Eventually.of_forall hS)
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hP)
  have hmain := hC3 (t - u) (by linarith) h1 _ _ hwc hac hw1 hw2
    (‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
        (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ *
      (Kdec * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1))) *
      (1 + C * C))
    (fun v => (hnorm v).trans (le_of_eq (by ring))) ρ hρs hρd _ hB1 hB2
  -- identify the integrand
  have hpt : ∀ v, Dp u (Y u (Yi t (x, v)))
      (0, κ • (Fg u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1)) =
      κ * inner ℝ ((InnerProductSpace.toDual ℝ (Pos d)).symm
        (((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
          (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) (fderiv ℝ (f u) (Y u (Yi t (x, v))))))
        (-∫ y, rieszPotential s y • gradient ρ ((Y u (Yi t (x, v))).1 - y)) := fun v => by
    rw [hFeq, hF'eq]
    exact phi_eq (congrFun hDp _) hd1 hd2 (hi1 _) (hi2 _) (hinner v)
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hmain (abs_nonneg _)

/-- The pointwise bound of `Dp u` at `Z = Y u (Yi t (x, v))` (A's `cg_bound`, order `1`, flow field `Fl`). -/
theorem dp_bound {BF Kdec u t : ℝ} {f : ℝ → Phase d → ℝ} {Fl : ℝ → Pos d → Pos d}
    {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF) (hDp : fderiv ℝ (f u) = Dp u)
    (hKdec : ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hK0 : 0 ≤ Kdec) (hut : u ≤ t) (h1 : t - u ≤ 1) (x v : Pos d) :
    ‖Dp u (Y u (Yi t (x, v)))‖ ≤
      Kdec * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) *
        (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  have h := cg_bound hFc hYc (flow_eq_one hYeq) hinv hB0 hKdec hK0 hut h1 x v 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one, hDp] at h

/-- F2b. The external-field part: `|∫ Df_u(Z)(0, X u Z.1) dv| ≤ Kdec W ⟨x⟩^{-(d+1)} BX ∫⟨v⟩^{-(d+1)}`. -/
theorem x_term_bound {BF BX Kdec u t : ℝ} {f : ℝ → Phase d → ℝ} {Fl X : ℝ → Pos d → Pos d}
    {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF) (hDp : fderiv ℝ (f u) = Dp u)
    (hKdec : ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hK0 : 0 ≤ Kdec) (hXb : ∀ y, ‖X u y‖ ≤ BX) (hut : u ≤ t) (h1 : t - u ≤ 1) (x : Pos d) :
    |∫ v, Dp u (Y u (Yi t (x, v))) (0, X u (Y u (Yi t (x, v))).1)| ≤
      Kdec * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * BX *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  set A := Kdec * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1))
  have hBX : 0 ≤ BX := (norm_nonneg _).trans (hXb 0)
  have hpt : ∀ v, ‖Dp u (Y u (Yi t (x, v))) (0, X u (Y u (Yi t (x, v))).1)‖ ≤
      A * BX * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun v => by
    have hd := dp_bound hFc hYc hYeq hinv hB0 hDp hKdec hK0 hut h1 x v
    have hp : ‖(((0 : Pos d), X u (Y u (Yi t (x, v))).1) : Phase d)‖ ≤ BX :=
      norm_prod_le_iff.2 ⟨by simp [hBX], hXb _⟩
    refine ((Dp u _).le_opNorm _).trans ?_
    calc ‖Dp u (Y u (Yi t (x, v)))‖ * ‖(((0 : Pos d), X u (Y u (Yi t (x, v))).1) : Phase d)‖
        ≤ (A * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * BX :=
          mul_le_mul hd hp (norm_nonneg _) ((norm_nonneg _).trans hd)
      _ = A * BX * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by ring
  have h := norm_integral_le_of_norm_le
    (KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight.const_mul (A * BX))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, Real.norm_eq_abs] at h
  exact h

/-- Integrability in `v` of `Dp u (Z v) (0, w v)` for continuous bounded `w` and `‖Dp u (Z v)‖ ≲ ⟨v⟩^{-(d+1)}`. -/
theorem integrable_dp_apply {u A Bw : ℝ} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ} {Z : Pos d → Phase d}
    {w : Pos d → Pos d} (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2)) (hZc : Continuous Z)
    (hwc : Continuous w) (hw : ∀ v, ‖w v‖ ≤ Bw)
    (hA : ∀ v, ‖Dp u (Z v)‖ ≤ A * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :
    Integrable (fun v => Dp u (Z v) (0, w v)) := by
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hw 0)
  have hc : Continuous (fun v => Dp u (Z v) (0, w v)) :=
    (hDpc.comp (continuous_const.prodMk hZc)).clm_apply (continuous_const.prodMk hwc)
  refine (KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight.const_mul (A * Bw)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have hp : ‖(((0 : Pos d), w v) : Phase d)‖ ≤ Bw := norm_prod_le_iff.2 ⟨by simp [hBw], hw v⟩
  refine ((Dp u (Z v)).le_opNorm _).trans ?_
  calc ‖Dp u (Z v)‖ * ‖(((0 : Pos d), w v) : Phase d)‖
      ≤ (A * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * Bw :=
        mul_le_mul (hA v) hp (norm_nonneg _) ((norm_nonneg _).trans (hA v))
    _ = A * Bw * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by ring

end KineticRiesz.Impl.LaneH.RemStab
