module

public import KineticRiesz.Impl.LaneD.TopAvg
public import KineticRiesz.Impl.LaneD.RegularAvg

/-!
# lem:local, node L2 (§13 (c4d)): the B-inequality at one point (lane D)

Source: proof of lem:local, l.9672-9700. Solve by variation of constants, project onto spatial derivatives, integrate in
terminal velocity, and estimate the order-`m` field terms by eq:regularavg.

`bIneq` assumes the following:
- `Q = ∫ Φ v dv`;
- the pointwise representation `Φ v = -κ Σ_{c ∈ S} ∫_0^t ⟪y_r(v), D^mF_r(w_r v)[a_{c,r}(v)]⟫ dr + Rest(v)`,
  with `F_r = -g_s ⋆ ∇ρ_r`;
- for each `r ∈ (0, t)`, the hypotheses of eq:regularavg (L3, A's `lemLocal_L3T`, now discharged) for `w_r`, `a_{c,r}`,
  `y_r` and `ρ_r`.
It concludes `|Q| ≤ ∫|Rest| + |κ| #S C M_y ∫_0^t (1 + (t-r)^{-σ}) B_ρ(r) dr`.

The singular Gronwall lemma (N1, SingularGronwall) consumes this form. The representation and the quantitative inputs
are supplied in L4 (TransTop, VarTop, SrcTop, ProjDeriv, FlowDeriv, QREstimate, ...).
Hypotheses on arbitrary functions; no frozen statement. L3 enters only through the staged, proved `lemLocal_L3T`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.BIneq

open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.CoordExp
  KineticRiesz.Impl.LaneD.TopAvg KineticRiesz.Impl.LaneD.RegularAvg

variable {d : ℕ}

theorem intervalIntegrable_kernel_mul {σ : ℝ} (hσ1 : σ < 1) {t : ℝ} {Bρ : ℝ → ℝ}
    (hB : ContinuousOn Bρ (Icc 0 t)) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => (1 + (t - r) ^ (-σ)) * Bρ r) volume 0 t := by
  have h1 : IntervalIntegrable (fun r : ℝ => (t - r) ^ (-σ)) volume 0 t := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := t - 0) (b := t - t) (r := -σ)
      (by linarith)).comp_sub_left t
    simpa using this
  refine ((intervalIntegrable_const (c := (1 : ℝ))).add h1).mul_continuousOn ?_
  rwa [uIcc_of_le ht]

theorem bIneq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ (m : ℕ) (M T A0 A1 : ℝ), 0 ≤ A0 → 0 ≤ A1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} (S : Finset ι) (t κ My R Q : ℝ), 0 < t → t ≤ T → 0 ≤ My →
    ∀ (ρ : ℝ → Pos d → ℝ) (Bρ : ℝ → ℝ) (w y : ℝ → Pos d → Pos d)
      (a : ι → ℝ → Fin m → Pos d → Pos d) (Rest Φ : Pos d → ℝ),
    Q = ∫ v, Φ v →
    (∀ v, Φ v = -κ * ∑ c ∈ S, (∫ r in (0 : ℝ)..t, inner ℝ (y r v)
        (iteratedFDeriv ℝ m (fun x => -conv (rieszPotential s) (gradient (ρ r)) x) (w r v)
          (fun j => a c r j v))) + Rest v) →
    (∀ c ∈ S, Integrable (fun p : ℝ × Pos d => inner ℝ (y p.1 p.2)
        (iteratedFDeriv ℝ m (fun x => -conv (rieszPotential s) (gradient (ρ p.1)) x) (w p.1 p.2)
          (fun j => a c p.1 j p.2))) ((volume.restrict (Ioc 0 t)).prod volume)) →
    Integrable Rest → ∫ v, |Rest v| ≤ R →
    ContinuousOn Bρ (Icc 0 t) →
    (∀ r ∈ Ioo 0 t, ContDiff ℝ 2 (w r)) →
    (∀ r ∈ Ioo 0 t, ∀ v, ‖fderiv ℝ (w r) v + (t - r) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ (t - r) / 2) →
    (∀ r ∈ Ioo 0 t, ∀ v, ‖iteratedFDeriv ℝ 2 (w r) v‖ ≤ M * (t - r)) →
    (∀ r ∈ Ioo 0 t, ∀ c j, ContDiff ℝ 1 (a c r j)) →
    (∀ r ∈ Ioo 0 t, ∀ c j v, ‖a c r j v‖ ≤ A0) →
    (∀ r ∈ Ioo 0 t, ∀ c j v, ‖fderiv ℝ (a c r j) v‖ ≤ A1) →
    (∀ r ∈ Ioo 0 t, ContDiff ℝ 1 (y r)) →
    (∀ r ∈ Ioo 0 t, ∀ v, ‖y r v‖ + ‖fderiv ℝ (y r) v‖ ≤ My * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
    (∀ r ∈ Ioo 0 t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ r)) →
    (∀ r ∈ Ioo 0 t, ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k (ρ r) x‖ ≤ C') →
    (∀ r ∈ Ioo 0 t, ∀ (I : Fin m → Fin d) x,
      |iteratedFDeriv ℝ m (ρ r) x (fun j => eb d (I j))| ≤ Bρ r) →
    (∀ r ∈ Ioo 0 t, ∀ I : Fin m → Fin d,
      ∫ x, |iteratedFDeriv ℝ m (ρ r) x (fun j => eb d (I j))| ≤ Bρ r) →
    |Q| ≤ R + |κ| * S.card * C * My * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r := by
  obtain ⟨σ, hσ0, hσ1, hTA⟩ := topAvg_le_of_hL3T (d := d) hs (lemLocal_L3T s hs)
  refine ⟨σ, hσ0, hσ1, fun m M T A0 A1 hA0 hA1 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hTA m M T A0 A1 hA0 hA1
  refine ⟨C, hC0, fun {ι} S t κ My R Q ht htT hMy ρ Bρ w y a Rest Φ hQ hrep hint hRi hRb hBc hw hDw
    hD2w ha haA0 haA1 hy hyM hρ hdec hBs hB1 => ?_⟩
  set μr : Measure ℝ := volume.restrict (Ioc 0 t) with hμr
  set Tc : ι → ℝ → Pos d → ℝ := fun c r v => inner ℝ (y r v)
    (iteratedFDeriv ℝ m (fun x => -conv (rieszPotential s) (gradient (ρ r)) x) (w r v)
      (fun j => a c r j v)) with hTc
  have hII : ∀ c v, (∫ r in (0 : ℝ)..t, Tc c r v) = ∫ r, Tc c r v ∂μr := fun c v =>
    intervalIntegral.integral_of_le ht.le
  -- integrability of the inner integrals in `v`
  have hint_v : ∀ c ∈ S, Integrable (fun v => ∫ r, Tc c r v ∂μr) :=
    fun c hc => (hint c hc).integral_prod_right
  -- per-`r` bound from eq:regularavg
  have hbound : ∀ c ∈ S, ∀ r ∈ Ioo 0 t, |∫ v, Tc c r v| ≤ C * (1 + (t - r) ^ (-σ)) * My * Bρ r :=
    fun c _ r hr => hC (t - r) (by linarith [hr.2]) (by linarith [hr.1]) (w r) (hw r hr) (hDw r hr)
      (hD2w r hr) (a c r) (ha r hr c) (haA0 r hr c) (haA1 r hr c) (y r) (hy r hr) My (hyM r hr)
      (ρ r) (hρ r hr) (hdec r hr) (Bρ r) (hBs r hr) (hB1 r hr)
  have hKI := intervalIntegrable_kernel_mul hσ1 hBc ht.le
  have hKI' : IntegrableOn (fun r => C * (1 + (t - r) ^ (-σ)) * My * Bρ r) (Ioc 0 t) := by
    have := (hKI.const_mul (C * My)).1
    refine this.congr_fun (fun r _ => by ring) measurableSet_Ioc
  have hswap : ∀ c ∈ S, |∫ v, ∫ r, Tc c r v ∂μr| ≤
      C * My * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r := by
    intro c hc
    rw [show (∫ v, ∫ r, Tc c r v ∂μr) = ∫ r, (∫ v, Tc c r v) ∂μr from
      (integral_integral_swap (f := fun r v => Tc c r v) (hint c hc)).symm]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hKI' ?_).trans (le_of_eq ?_)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      have hnull : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by
        simp [ae_iff]
      filter_upwards [hnull] with r hrt hr
      rw [Real.norm_eq_abs]
      exact hbound c hc r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩
    · rw [intervalIntegral.integral_of_le ht.le, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)
  -- assemble
  have hΦ : Φ = fun v => -κ * ∑ c ∈ S, (∫ r, Tc c r v ∂μr) + Rest v := by
    funext v
    rw [hrep v]
    congr 2
    exact Finset.sum_congr rfl fun c _ => hII c v
  have hsumI : Integrable (fun v => ∑ c ∈ S, ∫ r, Tc c r v ∂μr) :=
    integrable_finsetSum S fun c hc => hint_v c hc
  rw [hQ, hΦ, integral_add (hsumI.const_mul (-κ)) hRi, integral_const_mul,
    integral_finsetSum S fun c hc => hint_v c hc]
  have hR : |∫ v, Rest v| ≤ R := (abs_integral_le_integral_abs).trans hRb
  calc |-κ * ∑ c ∈ S, (∫ v, ∫ r, Tc c r v ∂μr) + ∫ v, Rest v|
      ≤ |κ| * (∑ c ∈ S, |∫ v, ∫ r, Tc c r v ∂μr|) + R := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hR)
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |κ| * (∑ _c ∈ S, C * My * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r) + R := by
        gcongr with c hc
        exact hswap c hc
    _ = R + |κ| * S.card * C * My * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Bρ r := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end KineticRiesz.Impl.LaneD.BIneq
