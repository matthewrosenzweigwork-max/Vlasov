module

public import KineticRiesz.Impl.LaneA.LocalUniqStep

/-!
# A, L8 (lem:local uniqueness): one application of eq:regularavg (D's L3, the binder `hL3`)

For `c ≤ u < t`, `τ = t - u` small, the inner integral of the density Duhamel formula,
`∫ dv Df'_u(Z_{u,t}(x,v))(0, κ (F_u - F'_u)(X_{u,t}(x,v)))`, is `κ ∫ amp · F[ρ_u](w(v)) dv` with
`w = X_{u,t}(x, ·)`, `amp = ∇_v f'_u ∘ Z_{u,t}(x, ·)` and `ρ_u` the density difference; `hL3` bounds it
by `C (1 + τ^{-σ}) Mamp B` with `Mamp ≲ ⟨x⟩^{-(d+1)}` and `B ≲ P` when `|ρ_u| ≤ P ⟨·⟩^{-(d+1)}`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- Uniform polynomial decay of the derivatives of orders `≤ 2`. -/
theorem decay_weight {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C) (N : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ K * ((1 + ‖z‖) ^ N)⁻¹ := by
  obtain ⟨C0, hC0⟩ := hdec 2 0
  obtain ⟨CN, hCN⟩ := hdec 2 N
  refine ⟨2 ^ N * (|C0| + |CN|), by positivity, fun t ht z j hj => ?_⟩
  have h0 := hC0 t ht z j hj
  have h1 := hCN t ht z j hj
  rw [pow_zero, one_mul] at h0
  have hp : 0 < (1 + ‖z‖) ^ N := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  have hD := norm_nonneg (iteratedFDeriv ℝ j (f t) z)
  calc ‖iteratedFDeriv ℝ j (f t) z‖ * (1 + ‖z‖) ^ N
      ≤ ‖iteratedFDeriv ℝ j (f t) z‖ * (2 ^ N * (1 + ‖z‖ ^ N)) :=
        mul_le_mul_of_nonneg_left
          (KineticRiesz.Impl.LaneD.SpatialDecay.one_add_pow_le N (norm_nonneg z)) hD
    _ = 2 ^ N * (‖iteratedFDeriv ℝ j (f t) z‖ + ‖z‖ ^ N * ‖iteratedFDeriv ℝ j (f t) z‖) := by
        ring
    _ ≤ 2 ^ N * (|C0| + |CN|) := by
        gcongr
        · exact h0.trans (le_abs_self _)
        · exact h1.trans (le_abs_self _)

/-- Weight transport along a short characteristic segment. -/
theorem zweight {κ : ℝ} {F : ℝ → Pos d → Pos d} {Y : ℝ → Phase d → Phase d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    {B0 : ℝ} (hB0 : ∀ t x, ‖F t x‖ ≤ B0) (w : Phase d) {u t : ℝ} (hut : u ≤ t) (h1 : t - u ≤ 1)
    (N : ℕ) :
    ((1 + ‖Y u w‖) ^ N)⁻¹ ≤ (2 * (1 + |κ| * B0)) ^ N * ((1 + ‖Y t w‖) ^ N)⁻¹ := by
  have hB : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 0)
  have hw := weight_le hFc hYc hYeq hB0 w hut
  have hW : (1 + (t - u)) * (1 + |κ| * B0 * (t - u)) ≤ 2 * (1 + |κ| * B0) := by
    have hk : 0 ≤ |κ| * B0 := mul_nonneg (abs_nonneg _) hB
    have e1 : 1 + (t - u) ≤ 2 := by linarith
    have e2 : 1 + |κ| * B0 * (t - u) ≤ 1 + |κ| * B0 := by nlinarith
    exact mul_le_mul e1 e2 (by nlinarith) (by norm_num)
  have hle : 1 + ‖Y t w‖ ≤ 2 * (1 + |κ| * B0) * (1 + ‖Y u w‖) :=
    hw.trans (mul_le_mul_of_nonneg_right hW (by positivity))
  have hp : (1 + ‖Y t w‖) ^ N ≤ (2 * (1 + |κ| * B0)) ^ N * (1 + ‖Y u w‖) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle N
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith

/-- Pointwise: the Duhamel integrand is `κ ⟨amp, F[ρ](w)⟩`. -/
theorem phi_eq {s κ : ℝ} {g : Phase d → ℝ} {Z : Phase d} {Dg : Phase d →L[ℝ] ℝ}
    (hDg : fderiv ℝ g Z = Dg) {φ ψ : Phase d → ℝ}
    (hφ : Differentiable ℝ (spatialDensity φ)) (hψ : Differentiable ℝ (spatialDensity ψ))
    (hiφ : Integrable (fun y => rieszPotential s y • gradient (spatialDensity φ) (Z.1 - y)))
    (hiψ : Integrable (fun y => rieszPotential s y • gradient (spatialDensity ψ) (Z.1 - y)))
    {a : Pos d} (ha : ∀ y, inner ℝ a y = fderiv ℝ g Z (0, y)) :
    Dg (0, κ • (rieszFieldSmooth s φ Z.1 - rieszFieldSmooth s ψ Z.1)) =
      κ * inner ℝ a (-∫ y, rieszPotential s y •
        gradient (fun q => spatialDensity φ q - spatialDensity ψ q) (Z.1 - y)) := by
  rw [← field_sub hφ hψ hiφ hiψ, ha, hDg]
  rw [show ((0 : Pos d), κ • (rieszFieldSmooth s φ Z.1 - rieszFieldSmooth s ψ Z.1)) =
    κ • (((0 : Pos d), rieszFieldSmooth s φ Z.1 - rieszFieldSmooth s ψ Z.1) : Phase d) by simp,
    map_smul, smul_eq_mul]


/-- The decay factor at `Z_{u,t}(x, v)`. -/
theorem cg_bound {κ BF Kdec : ℝ} {F : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hB0 : ∀ t x, ‖F t x‖ ≤ BF) {g : Phase d → ℝ}
    (hKdec : ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hK0 : 0 ≤ Kdec) {u t : ℝ} (hut : u ≤ t) (h1 : t - u ≤ 1) (x v : Pos d) (j : ℕ)
    (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j g (Y u (Yi t (x, v)))‖ ≤
      Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) *
        (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  have hz := zweight hFc hYc hYeq hB0 (Yi t (x, v)) hut h1 (2 * (d + 1))
  rw [hinv] at hz
  have hs := weight_split ((x, v) : Phase d)
  rw [vweight_eq x, vweight_eq v]
  refine (hKdec _ j hj).trans ?_
  have hW : 0 ≤ (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) := by
    have : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
    positivity
  calc Kdec * ((1 + ‖Y u (Yi t (x, v))‖) ^ (2 * (d + 1)))⁻¹
      ≤ Kdec * ((2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) *
          ((1 + ‖((x, v) : Phase d)‖) ^ (2 * (d + 1)))⁻¹) := mul_le_mul_of_nonneg_left hz hK0
    _ ≤ Kdec * ((2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) *
          (((1 + ‖x‖) ^ (d + 1))⁻¹ * ((1 + ‖v‖) ^ (d + 1))⁻¹)) := by
        gcongr
    _ = _ := by ring

/-- The `w`-hypotheses of eq:regularavg for `w = X_{u,t}(x, ·)`. -/
theorem w_hyps {κ BF C u t : ℝ} {F : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d}
    (hF : IsJC F) (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hut : u < t) (h1 : t - u ≤ 1) (hC : 1 ≤ C)
    (hsmall : |κ| * BF * C ^ 3 * (t - u) ≤ 1 / 2)
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (F σ) x‖ ≤ BF)
    (hYb : ∀ σ ∈ Icc u t, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C) (x : Pos d) :
    ContDiff ℝ 2 (fun v => (Y u (Yi t (x, v))).1) ∧
      (∀ v, ‖fderiv ℝ (fun v => (Y u (Yi t (x, v))).1) v +
        (t - u) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ (t - u) / 2) ∧
      ∀ v, ‖iteratedFDeriv ℝ 2 (fun v => (Y u (Yi t (x, v))).1) v‖ ≤
        (2 * (|κ| * BF) * C ^ 4) * (t - u) := by
  obtain ⟨hc, hb⟩ := w_bounds hF hYJ hYi hYeq hinv hut.le hC hFb hYb hYib x
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hFb 0 0 0 (by norm_num))
  have hτ : 0 < t - u := by linarith
  have hk : 0 ≤ |κ| * BF * C ^ 3 := by positivity
  refine ⟨hc, fun v => (hb v).1.trans ?_, fun v => (hb v).2.trans ?_⟩
  · have e : |κ| * BF * C ^ 2 * (t - u) ^ 2 * C = (|κ| * BF * C ^ 3 * (t - u)) * (t - u) := by
      ring
    rw [e]
    nlinarith
  · have e : 2 * (|κ| * BF * C ^ 2 * (t - u) ^ 2) * C ^ 2 =
        (2 * (|κ| * BF) * C ^ 4 * (t - u)) * (t - u) := by ring
    rw [e]
    have : 0 ≤ 2 * (|κ| * BF) * C ^ 4 * (t - u) := by positivity
    nlinarith


/-- One application of `hL3` (for a fixed `M`, with constant `C3`). -/
theorem inner_bound {s κ σ BF C Kdec C3 P a b u t : ℝ} {f f' : ℝ → Phase d → ℝ}
    {F F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hC3 : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ (2 * (|κ| * BF) * C ^ 4) * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C3 * (1 + τ ^ (-σ)) * Mamp * B)
    (hF : IsJC F) (hFeq : F u = rieszFieldSmooth s (f u)) (hF'eq : F' u = rieszFieldSmooth s (f' u))
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (F σ) x‖ ≤ BF)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hut : u < t) (h1 : t - u ≤ 1) (hC : 1 ≤ C)
    (hsmall : |κ| * BF * C ^ 3 * (t - u) ≤ 1 / 2)
    (hYb : ∀ σ ∈ Icc u t, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hf's : ContDiff ℝ ∞ (f' u)) (hDp : fderiv ℝ (f' u) = Dp u)
    (hKdec : ∀ z, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (f' u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hK0 : 0 ≤ Kdec)
    (hd1 : Differentiable ℝ (spatialDensity (f u))) (hd2 : Differentiable ℝ (spatialDensity (f' u)))
    (hi1 : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f u)) (p - y)))
    (hi2 : ∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f' u)) (p - y)))
    (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => spatialDensity (f u) y - spatialDensity (f' u) y))
    (hρd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
      ‖iteratedFDeriv ℝ k (fun y => spatialDensity (f u) y - spatialDensity (f' u) y) x‖ ≤ C')
    (hP : 0 ≤ P)
    (hS : ∀ y, |spatialDensity (f u) y - spatialDensity (f' u) y| ≤
      P * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) (x : Pos d) :
    |∫ v, Dp u (Y u (Yi t (x, v))) (0, κ • (F u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1))|
      ≤ |κ| * (C3 * (1 + (t - u) ^ (-σ)) *
        (‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ *
          (Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1))) *
          (1 + C * C)) *
        (P * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))))) := by
  have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) := hF.continuous
  have hB0 : ∀ σ x, ‖F σ x‖ ≤ BF := fun σ x => by
    have := hFb σ x 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨hwc, hw1, hw2⟩ := w_hyps hF hYJ hYi hYeq hinv hut h1 hC hsmall hFb hYb hYib x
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
    cg_bound hFc hYJ.continuous hYeq hinv hB0 hKdec hK0 hut.le h1 x v j hj
  have hA := amp_bound hf's hZ hD hCg
  dsimp only at hA
  obtain ⟨hac, hinner, hnorm⟩ := hA
  -- the density difference
  set ρ : Pos d → ℝ := fun y => spatialDensity (f u) y - spatialDensity (f' u) y with hρdef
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
      (Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1))) *
      (1 + C * C))
    (fun v => (hnorm v).trans (le_of_eq (by ring))) ρ hρs hρd _ hB1 hB2
  -- identify the integrand
  have hpt : ∀ v, Dp u (Y u (Yi t (x, v)))
      (0, κ • (F u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1)) =
      κ * inner ℝ ((InnerProductSpace.toDual ℝ (Pos d)).symm
        (((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
          (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) (fderiv ℝ (f' u) (Y u (Yi t (x, v))))))
        (-∫ y, rieszPotential s y • gradient ρ ((Y u (Yi t (x, v))).1 - y)) := fun v => by
    rw [hFeq, hF'eq]
    exact phi_eq (congrFun hDp _) hd1 hd2 (hi1 _) (hi2 _) (hinner v)
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hmain (abs_nonneg _)

end KineticRiesz.LaneA.LocalUniq
