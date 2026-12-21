module

public import KineticRiesz.Impl.LaneA.LocalUniqMain
public import KineticRiesz.Impl.LaneA.LocalUniqRev
public import KineticRiesz.Impl.LaneA.LocalSupport

/-!
# A, L8 (lem:local uniqueness): assembly of `lemLocal_uniq`

- the data of a solution on `[a, b]`: the clamped field, the equation in transport form, the
  jointly continuous `D_z f`, the densities;
- `zero_on_step`: on `[c, t]` with `t - c ≤ h`, `f_c = f'_c` forces `f = f'` (halving the weighted
  bound of the density difference with `contract`, then Duhamel with zero force difference);
- `forward_uniq`: induction over the steps `[nh, (n+1)h]`; `lemLocal_uniq`: plus time reversal.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

section Data

variable {s κ a b : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

theorem sol_slices (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) :
    ∀ i : Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
  KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf.smooth

theorem sol_dec (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc a b) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C :=
  fun k L => by
    obtain ⟨C, hC⟩ := hf.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩

/-- The clamped field is jointly `C^∞` with bounded derivatives. -/
theorem sol_field (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hab : a < b)
    (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) :
    IsJC (fun t => rieszFieldSmooth s (f (projIcc a b hab.le t))) ∧
      ∀ j : ℕ, ∃ B : ℝ, ∀ t x,
        ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f (projIcc a b hab.le t))) x‖ ≤ B := by
  refine ⟨⟨fun t => KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs
    (sol_slices hf) (sol_dec hf) (projIcc a b hab.le t), fun j =>
    KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hab
      hf.smooth hf.decay j⟩, fun j => ?_⟩
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
    hs (sol_slices hf) (sol_dec hf) j
  exact ⟨B, fun t x => hB _ x⟩

theorem sol_eq (hab : a < b) (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) :
    ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f (projIcc a b hab.le t)) z.1)))
      (Icc a b) t := fun t ht z => by
  have h := hf.equation t ht z
  have hP : ((projIcc a b hab.le t : Icc a b) : ℝ) = t := by rw [projIcc_of_mem hab.le ht]
  simpa [hP] using h

theorem sol_dp (hab : a < b) (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) :
    Continuous (fun p : ℝ × Phase d => fderiv ℝ (f (projIcc a b hab.le p.1)) p.2) := by
  have h := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_slice hab hf.smooth 1
  have hm : Continuous (fun p : ℝ × Phase d => ((projIcc a b hab.le p.1, p.2) : Icc a b × Phase d)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have e : (fun p : ℝ × Phase d => fderiv ℝ (f (projIcc a b hab.le p.1)) p.2) = fun p =>
      continuousMultilinearCurryFin1 ℝ (Phase d) ℝ
        (iteratedFDeriv ℝ 1 (f (projIcc a b hab.le p.1)) p.2) := by
    funext p; refine ContinuousLinearMap.ext fun h => ?_; simp [iteratedFDeriv_one_apply]
  rw [e]
  exact (continuousMultilinearCurryFin1 ℝ (Phase d) ℝ).continuous.comp (h.comp hm)

theorem sol_density (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f) (N : ℕ) :
    KineticRiesz.Impl.LaneD.SpatialDecay.DecayAllU (N : ℝ)
      (fun i : Icc a b => spatialDensity (f i)) :=
  KineticRiesz.Impl.LaneD.SpatialDecay.decayAll_spatialDensity (sol_slices hf) (sol_dec hf) N

end Data

theorem norm_pow_mul_weight_le (x : Pos d) (L : ℕ) :
    ‖x‖ ^ L * (1 + ‖x‖) ^ (-(L : ℝ)) ≤ 1 := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) L

/-- Decay of the density difference. -/
theorem rho_decay {a b : ℝ} {ρ1 ρ2 : Icc a b → Pos d → ℝ}
    (h1 : ∀ N : ℕ, KineticRiesz.Impl.LaneD.SpatialDecay.DecayAllU (N : ℝ) ρ1)
    (h2 : ∀ N : ℕ, KineticRiesz.Impl.LaneD.SpatialDecay.DecayAllU (N : ℝ) ρ2) (i : Icc a b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ρ1 i y - ρ2 i y) ∧
      ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
        ‖iteratedFDeriv ℝ k (fun y => ρ1 i y - ρ2 i y) x‖ ≤ C' := by
  refine ⟨((h1 0).1 i).sub ((h2 0).1 i), fun k L => ?_⟩
  obtain ⟨C1, hC1⟩ := (h1 L).2 k
  obtain ⟨C2, hC2⟩ := (h2 L).2 k
  refine ⟨|C1| + |C2|, fun x => ?_⟩
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [show (fun y => ρ1 i y - ρ2 i y) = ρ1 i - ρ2 i from rfl,
    iteratedFDeriv_sub_apply (((h1 L).1 i).contDiffAt.of_le hk) (((h2 L).1 i).contDiffAt.of_le hk)]
  have hw := norm_pow_mul_weight_le x L
  have hx : 0 ≤ ‖x‖ ^ L := by positivity
  have hW : 0 ≤ (1 + ‖x‖) ^ (-(L : ℝ)) := by positivity
  calc ‖x‖ ^ L * ‖iteratedFDeriv ℝ k (ρ1 i) x - iteratedFDeriv ℝ k (ρ2 i) x‖
      ≤ ‖x‖ ^ L * ((|C1| + |C2|) * (1 + ‖x‖) ^ (-(L : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hx
        have a1 := (hC1 i x).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hW)
        have a2 := (hC2 i x).trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hW)
        linarith
    _ = (|C1| + |C2|) * (‖x‖ ^ L * (1 + ‖x‖) ^ (-(L : ℝ))) := by ring
    _ ≤ (|C1| + |C2|) * 1 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = |C1| + |C2| := mul_one _

theorem zero_of_halving {r P0 w : ℝ} (hw : 0 ≤ w) (h : ∀ n : ℕ, |r| ≤ P0 / 2 ^ n * w) :
    r = 0 := by
  have ht : Tendsto (fun n : ℕ => P0 / 2 ^ n * w) atTop (𝓝 (0 * w)) := by
    refine Tendsto.mul_const w ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul P0
    simpa [div_eq_mul_inv, one_div, inv_pow] using this
  rw [zero_mul] at ht
  have := ge_of_tendsto ht (Eventually.of_forall h)
  exact abs_nonpos_iff.1 this


/-- Duhamel along characteristics, in the form used for the conclusion. -/
theorem duhamel_char {κ a b : ℝ} (hab : a < b) {f f' : ℝ → Phase d → ℝ}
    {F F' : ℝ → Pos d → Pos d} {Y : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hsm' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F t z.1))) (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z)
      (-(fderiv ℝ (f' t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hF : IsJC F) (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2)) (hYJ : IsJC Y)
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f' u) = Dp u)
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (hfc : f c = f' c)
    (w : Phase d) :
    f t (Y t w) - f' t (Y t w) =
      -∫ u in c..t, Dp u (Y u w) (0, κ • (F u (Y u w).1 - F' u (Y u w).1)) := by
  have hFc := hF.continuous
  have hYc := hYJ.continuous
  have hYd : ∀ w u, HasDerivAt (fun u => Y u w) (((Y u w).2, κ • F u (Y u w).1) : Phase d) u :=
    fun w u => by
      have h := ((kin_cont (κ := κ) hFc hYc w).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
      have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u,
          (((Y r w).2, κ • F r (Y r w).1) : Phase d) := funext fun u => hYeq u w
      rw [e]; exact h
  have hΦc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2 (0, κ • (F p.1 p.2.1 - F' p.1 p.2.1))) := by
    have h2 : Continuous (fun p : ℝ × Phase d => (((0 : Pos d), κ • (F p.1 p.2.1 - F' p.1 p.2.1)) :
        Phase d)) :=
      continuous_const.prodMk (((hFc.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).sub (hF'.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd)))).const_smul κ)
    exact hDpc.clm_apply h2
  refine duhamel_point hab hsm hsm' heq heq' (Y := Y) hYd
    (Φ := fun u z => Dp u z (0, κ • (F u z.1 - F' u z.1))) (fun u hu z => ?_)
    (fun w => hΦc.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const))))
    hc ht hct hfc w
  rw [hDp u hu]
  congr 1
  ext <;> simp [smul_sub]

theorem zero_on_step {s κ σ a b BF C Kdec C3 h : ℝ} (hab : a < b) {f f' : ℝ → Phase d → ℝ}
    {F F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hC30 : 0 ≤ C3)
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
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hsm' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F t z.1))) (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z)
      (-(fderiv ℝ (f' t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hF : IsJC F) (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2))
    (hFeq : ∀ u ∈ Icc a b, F u = rieszFieldSmooth s (f u))
    (hF'eq : ∀ u ∈ Icc a b, F' u = rieszFieldSmooth s (f' u))
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (F σ) x‖ ≤ BF) (hB0' : ∀ σ x, ‖F' σ x‖ ≤ BF)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hC : 1 ≤ C)
    (hYb : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi σ) z‖ ≤ C)
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f' u) = Dp u)
    (hf's : ∀ u ∈ Icc a b, ContDiff ℝ ∞ (f' u))
    (hKdec : ∀ u ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f' u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (hK0 : 0 ≤ Kdec)
    (hdi : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f t (x, v)))
    (hdi' : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f' t (x, v)))
    (hd1 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f u)))
    (hd2 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f' u)))
    (hi1 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f u)) (p - y)))
    (hi2 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f' u)) (p - y)))
    (hρs : ∀ u ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => spatialDensity (f u) y - spatialDensity (f' u) y))
    (hρd : ∀ u ∈ Icc a b, ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
      ‖iteratedFDeriv ℝ k (fun y => spatialDensity (f u) y - spatialDensity (f' u) y) x‖ ≤ C')
    (hh1 : h ≤ 1) (hhs : |κ| * BF * C ^ 3 * h ≤ 1 / 2)
    (hhA : |κ| * C3 * ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * Kdec *
          (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + C * C) *
          (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))) *
          (h + h ^ (1 - σ) / (1 - σ)) ≤ 1 / 2)
    (hS0 : ∃ P0, 0 ≤ P0 ∧ ∀ u ∈ Icc a b, ∀ y,
      |spatialDensity (f u) y - spatialDensity (f' u) y| ≤ P0 * (1 + ‖y‖) ^ (-((d : ℝ) + 1)))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (hth : t - c ≤ h)
    (hfc : f c = f' c) : f t = f' t := by
  obtain ⟨P0, hP0, hP0b⟩ := hS0
  have hsub : ∀ u ∈ Icc c t, u ∈ Icc a b := fun u hu => ⟨hc.1.trans hu.1, hu.2.trans ht.2⟩
  have hn : ∀ n : ℕ, ∀ u ∈ Icc c t, ∀ y, |spatialDensity (f u) y - spatialDensity (f' u) y| ≤
      P0 / 2 ^ n * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => intro u hu y; simpa using hP0b u (hsub u hu) y
    | succ n ih =>
      have := contract hab hσ0 hσ1 hC30 hC3 hsm hsm' heq heq' hF hF' hFeq hF'eq hFb hB0' hYJ hYi
        hYeq hinv hC hYb hYib hDpc hDp hf's hKdec hK0 hdi hdi' hd1 hd2 hi1 hi2 hρs hρd hh1 hhs hhA
        hc ht hct hth hfc (by positivity) ih
      intro u hu y
      refine (this u hu y).trans (le_of_eq ?_)
      rw [pow_succ, div_div]
  have hzero : ∀ u ∈ Icc c t, spatialDensity (f u) = spatialDensity (f' u) := fun u hu =>
    funext fun y => sub_eq_zero.1 (zero_of_halving (vweight_nonneg y) fun n => hn n u hu y)
  have hFF : ∀ u ∈ Icc c t, F u = F' u := fun u hu => by
    rw [hFeq u (hsub u hu), hF'eq u (hsub u hu)]
    funext x
    simp only [rieszFieldSmooth, hzero u hu]
  funext z
  have hd := duhamel_char hab hsm hsm' heq heq' hF hF' hYJ hYeq hDpc hDp hc ht hct hfc (Yi t z)
  rw [hinv] at hd
  have hI : (∫ u in c..t, Dp u (Y u (Yi t z)) (0, κ • (F u (Y u (Yi t z)).1 -
      F' u (Y u (Yi t z)).1))) = ∫ u in c..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hct] at hu
    simp only [hFF u hu, sub_self, smul_zero]
    exact (Dp u (Y u (Yi t z))).map_zero
  rw [hI, intervalIntegral.integral_zero, neg_zero, sub_eq_zero] at hd
  exact hd


/-- One short step for a pair of solutions on `[a, b]`. -/
theorem forward_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hL3 : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C * (1 + τ ^ (-σ)) * Mamp * B) {κ a b : ℝ} (hab : a < b) {f₀ : Phase d → ℝ} {f f' : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f)
    (hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f') :
    ∃ h > 0, ∀ c t, c ∈ Icc a b → t ∈ Icc a b → c ≤ t → t - c ≤ h → f c = f' c → f t = f' t := by
  obtain ⟨hFJ, hFbd⟩ := sol_field hs hab hf
  obtain ⟨hF'J, hF'bd⟩ := sol_field hs hab hf'
  obtain ⟨B0, hB0⟩ := hFbd 0
  obtain ⟨B1, hB1⟩ := hFbd 1
  obtain ⟨B2, hB2⟩ := hFbd 2
  obtain ⟨B0', hB0'⟩ := hF'bd 0
  have hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
      (rieszFieldSmooth s (f (projIcc a b hab.le σ))) x‖ ≤ |B0| + |B1| + |B2| + |B0'| := by
    intro σ x j hj
    have a0 := abs_nonneg B0
    have a1 := abs_nonneg B1
    have a2 := abs_nonneg B2
    have a3 := abs_nonneg B0'
    interval_cases j
    · linarith [hB0 σ x, le_abs_self B0]
    · linarith [hB1 σ x, le_abs_self B1]
    · linarith [hB2 σ x, le_abs_self B2]
  have hF'b : ∀ σ x, ‖rieszFieldSmooth s (f' (projIcc a b hab.le σ)) x‖ ≤
      |B0| + |B1| + |B2| + |B0'| := by
    intro σ x
    have := hB0' σ x
    rw [norm_iteratedFDeriv_zero] at this
    linarith [le_abs_self B0', abs_nonneg B0, abs_nonneg B1, abs_nonneg B2]
  have hH := kin_isSmoothBddField hFJ hFbd κ
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, -, -, -, hbd⟩ := flow_smooth hH
  have hYJ : IsJC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hinv' : ∀ t z, Y t (Yi t z) = z := fun t z => (hinv t).2 z
  obtain ⟨C1, hC1⟩ := hbd (|a| + |b|) 1 le_rfl
  obtain ⟨C2, hC2⟩ := hbd (|a| + |b|) 2 (by norm_num)
  have hT : ∀ σ ∈ Icc a b, σ ∈ Icc (-(|a| + |b|)) (|a| + |b|) := fun σ hσ =>
    ⟨by linarith [neg_abs_le a, abs_nonneg b, hσ.1], by linarith [le_abs_self b, abs_nonneg a, hσ.2]⟩
  have hC : (1 : ℝ) ≤ max 1 (max C1 C2) := le_max_left _ _
  have hYb : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ max 1 (max C1 C2) := by
    intro σ hσ z j h1 h2
    interval_cases j
    · exact (hC1 σ (hT σ hσ) z).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC2 σ (hT σ hσ) z).1.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hYib : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j (Yi σ) z‖ ≤ max 1 (max C1 C2) := by
    intro σ hσ z j h1 h2
    interval_cases j
    · exact (hC1 σ (hT σ hσ) z).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC2 σ (hT σ hσ) z).2.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDp : ∀ u ∈ Icc a b, fderiv ℝ (f' u) =
      (fun u z => fderiv ℝ (f' (projIcc a b hab.le u)) z) u := fun u hu => by
    funext z
    simp only [projIcc_of_mem hab.le hu]
  obtain ⟨Kdec, hK0, hKdec⟩ := decay_weight hf'.decay (2 * (d + 1))
  have hFeq : ∀ u ∈ Icc a b, rieszFieldSmooth s (f (projIcc a b hab.le u)) =
      rieszFieldSmooth s (f u) := fun u hu => by simp only [projIcc_of_mem hab.le hu]
  have hF'eq : ∀ u ∈ Icc a b, rieszFieldSmooth s (f' (projIcc a b hab.le u)) =
      rieszFieldSmooth s (f' u) := fun u hu => by simp only [projIcc_of_mem hab.le hu]
  have hd1 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f u)) := fun u hu =>
    ((sol_density hf 0).1 ⟨u, hu⟩).differentiable (by simp)
  have hd2 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f' u)) := fun u hu =>
    ((sol_density hf' 0).1 ⟨u, hu⟩).differentiable (by simp)
  have hρ := fun u (hu : u ∈ Icc a b) =>
    rho_decay (fun N => sol_density hf N) (fun N => sol_density hf' N) ⟨u, hu⟩
  obtain ⟨σ, hσ0, hσ1, hM⟩ := hL3
  obtain ⟨C3, hC30, hC3⟩ := hM (2 * (|κ| * (|B0| + |B1| + |B2| + |B0'|)) * max 1 (max C1 C2) ^ 4)
  obtain ⟨δ, hδ, hsmall⟩ := exists_small (σ := σ) (A := |κ| * C3 *
    ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * Kdec *
    (2 * (1 + |κ| * (|B0| + |B1| + |B2| + |B0'|))) ^ (2 * (d + 1)) *
    (1 + max 1 (max C1 C2) * max 1 (max C1 C2)) *
    (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1)))) hσ1
  set K := |κ| * (|B0| + |B1| + |B2| + |B0'|) * max 1 (max C1 C2) ^ 3 with hKdef
  have hK : 0 ≤ K := by positivity
  set h := min (min 1 (1 / (2 * K + 1))) (δ / 2) with hhdef
  have hpos : 0 < h := lt_min (lt_min one_pos (by positivity)) (by linarith)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hhs : K * h ≤ 1 / 2 := by
    have h2 : h ≤ 1 / (2 * K + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc K * h ≤ K * (1 / (2 * K + 1)) := mul_le_mul_of_nonneg_left h2 hK
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  have hhA := hsmall h hpos.le (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  obtain ⟨Cr1, hCr1⟩ := (sol_density hf (d + 1)).2 0
  obtain ⟨Cr2, hCr2⟩ := (sol_density hf' (d + 1)).2 0
  have hS0 : ∃ P0, 0 ≤ P0 ∧ ∀ u ∈ Icc a b, ∀ y,
      |spatialDensity (f u) y - spatialDensity (f' u) y| ≤
        P0 * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    refine ⟨|Cr1| + |Cr2|, by positivity, fun u hu y => ?_⟩
    have e1 := hCr1 ⟨u, hu⟩ y
    have e2 := hCr2 ⟨u, hu⟩ y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at e1 e2
    have hc : (((d + 1 : ℕ) : ℝ)) = (d : ℝ) + 1 := by push_cast; ring
    rw [hc] at e1 e2
    have hw := vweight_nonneg y
    have f1 := e1.trans (mul_le_mul_of_nonneg_right (le_abs_self Cr1) hw)
    have f2 := e2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cr2) hw)
    calc |spatialDensity (f u) y - spatialDensity (f' u) y|
        ≤ |spatialDensity (f u) y| + |spatialDensity (f' u) y| := abs_sub _ _
      _ ≤ _ := by linarith
  refine ⟨h, hpos, fun c t hc ht hct hth hfc => ?_⟩
  exact zero_on_step (F := fun t => rieszFieldSmooth s (f (projIcc a b hab.le t)))
    (F' := fun t => rieszFieldSmooth s (f' (projIcc a b hab.le t))) (Y := Y) (Yi := Yi)
    (Dp := fun u z => fderiv ℝ (f' (projIcc a b hab.le u)) z)
    hab hσ0 hσ1 hC30 hC3 hf.smooth hf'.smooth (sol_eq hab hf) (sol_eq hab hf') hFJ
    hF'J.continuous hFeq hF'eq hFb hF'b hYJ (fun t => (hYs t).2) hYeq hinv' hC hYb hYib
    (sol_dp hab hf') hDp (fun u hu => KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice hu
      hf'.smooth) hKdec hK0 hf.density_integrable hf'.density_integrable hd1 hd2
    hf.force_integrable hf'.force_integrable (fun u hu => (hρ u hu).1) (fun u hu => (hρ u hu).2)
    hh1 hhs hhA hS0 hc ht hct hth hfc

/-- Uniqueness forward in time. -/
theorem forward_uniq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hL3 : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C * (1 + τ ^ (-σ)) * Mamp * B) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {f f' : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) (hf' : IsSmoothRieszSol s κ f₀ a b f') :
    ∀ t ∈ Icc 0 b, f t = f' t := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have hf1' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f' := hf'
  intro t ht
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have h0 : t = 0 := by linarith [ht.1, ht.2]
    rw [h0, hf1.initial, hf1'.initial]
  have hab : a < b := by linarith
  obtain ⟨h, hh, hstep⟩ := forward_step hs hL3 hab hf1 hf1'
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 b, t ≤ n * h → f t = f' t := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have h0 : t = 0 := by simp at htn; linarith [ht.1]
      rw [h0, hf1.initial, hf1'.initial]
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ n * h
      · exact ih t ht hle
      · push_neg at hle
        have hc0 : 0 ≤ (n : ℝ) * h := by positivity
        have hcb : (n : ℝ) * h ≤ b := hle.le.trans ht.2
        have hfc := ih (n * h) ⟨hc0, hcb⟩ le_rfl
        refine hstep (n * h) t ⟨ha.trans hc0, hcb⟩ ⟨ha.trans ht.1, ht.2⟩ hle.le ?_ hfc
        push_cast at htn
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (b / h)
  refine key n t ht ?_
  have := (div_le_iff₀ hh).1 hn
  linarith [ht.2]

/-- L8: uniqueness (the second conjunct of `lem_local` clause (1)), given D's L3 estimate. -/
theorem lemLocal_uniq {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ)
    (hL3 : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C * (1 + τ ^ (-σ)) * Mamp * B) :
    ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
      IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t := by
  intro κ a b ha hb f f' hf hf' t ht
  rcases le_total 0 t with h0 | h0
  · exact forward_uniq hs hL3 ha hb hf hf' t ⟨h0, ht.2⟩
  · have hr := forward_uniq hs hL3 (by linarith : -b ≤ 0) (by linarith : 0 ≤ -a)
      (isSmoothRieszSol_rev hf) (isSmoothRieszSol_rev hf') (-t) ⟨by linarith, by linarith [ht.1]⟩
    funext z
    have := congrFun hr (vflip z)
    simpa [vflip_vflip] using this

end KineticRiesz.LaneA.LocalUniq
