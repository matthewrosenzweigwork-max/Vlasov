module

public import KineticRiesz.Impl.LaneD.FieldDeriv
public import KineticRiesz.Impl.LaneD.CoordExp
public import KineticRiesz.Impl.LaneD.FieldQuant

/-!
# lem:local, node L2 (§11(c3)): the top-order averaged field term, conditional on L3 (lane D)

Source: proof of lem:local, l.9672-9686 ("project onto pure spatial derivatives and integrate in terminal velocity.
The terms of order m on the field then require estimating, componentwise, eq:regularavg").

`topAvg_le_of_hL3T` bounds `|∫ v, ⟪y v, D^m F[ρ](w v)[a₁ v, …, a_m v]⟫|` by `C (1 + τ^{-σ}) M_y B_ρ`.
- `F[ρ] = -g_s ⋆ ∇ρ`.
- The directions `a_j` depend on `v` and are only `C¹`-bounded.
- `B_ρ` bounds the sup and `L¹` norms of the coordinate derivatives `D^mρ(·)[b ∘ I]`.
Route: CoordExp (coordinate expansion), FieldDeriv (`D^mF[ρ][b∘I] = F[ρ_I]`), then L3 for each multi-index.

CONDITIONAL: the long-interval L3 statement `hL3T` (Workers/D/shared/L3T_interface.lean.txt, owner A) is an explicit
hypothesis. The `_of_hL3T` name marks this; nothing here reaches the provider until A's L3 discharges it.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.TopAvg

open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldDeriv
  KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldQuant
  KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.JointCont

/-- `C¹` bounds for a finite product of real functions. -/
theorem prod_C1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A0 A1 : ℝ} (hA0 : 0 ≤ A0)
    (hA1 : 0 ≤ A1) : ∀ (m : ℕ) (f : Fin m → E → ℝ), (∀ j, ContDiff ℝ 1 (f j)) →
      (∀ j v, |f j v| ≤ A0) → (∀ j v, ‖fderiv ℝ (f j) v‖ ≤ A1) →
      ContDiff ℝ 1 (fun v => ∏ j, f j v) ∧ (∀ v, |∏ j, f j v| ≤ A0 ^ m) ∧
        ∀ v, ‖fderiv ℝ (fun v => ∏ j, f j v) v‖ ≤ m * A0 ^ (m - 1) * A1
  | 0, f, _, _, _ => by
    refine ⟨by simpa using contDiff_const, fun v => by simp, fun v => ?_⟩
    simp
  | m + 1, f, hf, hb, hd => by
    obtain ⟨ih1, ih2, ih3⟩ := prod_C1 hA0 hA1 m (fun j => f j.succ) (fun j => hf _) (fun j => hb _)
      (fun j => hd _)
    have he : (fun v => ∏ j, f j v) = fun v => f 0 v * ∏ j : Fin m, f j.succ v :=
      funext fun v => Fin.prod_univ_succ _
    rw [he]
    refine ⟨(hf 0).mul ih1, fun v => ?_, fun v => ?_⟩
    · rw [Fin.prod_univ_succ, abs_mul, pow_succ']
      exact mul_le_mul (hb 0 v) (ih2 v) (abs_nonneg _) hA0
    · have d0 : DifferentiableAt ℝ (f 0) v := (hf 0).differentiable (by norm_num) v
      have d1 : DifferentiableAt ℝ (fun v => ∏ j : Fin m, f j.succ v) v :=
        ih1.differentiable (by norm_num) v
      have hfd : fderiv ℝ (fun v => f 0 v * ∏ j : Fin m, f j.succ v) v =
          f 0 v • fderiv ℝ (fun v => ∏ j : Fin m, f j.succ v) v +
            (∏ j : Fin m, f j.succ v) • fderiv ℝ (f 0) v := fderiv_mul d0 d1
      rw [hfd]
      calc ‖f 0 v • fderiv ℝ (fun v => ∏ j : Fin m, f j.succ v) v +
            (∏ j : Fin m, f j.succ v) • fderiv ℝ (f 0) v‖
          ≤ |f 0 v| * ‖fderiv ℝ (fun v => ∏ j : Fin m, f j.succ v) v‖ +
            |∏ j : Fin m, f j.succ v| * ‖fderiv ℝ (f 0) v‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ A0 * (m * A0 ^ (m - 1) * A1) + A0 ^ m * A1 :=
            add_le_add (mul_le_mul (hb 0 v) (ih3 v) (norm_nonneg _) hA0)
              (mul_le_mul (ih2 v) (hd 0 v) (norm_nonneg _) (pow_nonneg hA0 _))
        _ = ((m + 1 : ℕ) : ℝ) * A0 ^ (m + 1 - 1) * A1 := by
            rcases m with _ | m
            · simp
            · simp only [Nat.add_sub_cancel, pow_succ]
              push_cast
              ring

variable {d : ℕ}

/-- Rapid decrease in the `‖x‖^L` form gives `DecayAll N`. -/
theorem decayAll_of_rapid {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) (N : ℕ) :
    DecayAll (N : ℝ) ρ := by
  refine ⟨hρ, fun k => ?_⟩
  obtain ⟨C0, hC0⟩ := hdec k 0
  obtain ⟨CN, hCN⟩ := hdec k N
  refine ⟨2 ^ N * (C0 + CN), fun x => ?_⟩
  have hD := norm_nonneg (iteratedFDeriv ℝ k ρ x)
  have h0 := hC0 x
  rw [pow_zero, one_mul] at h0
  have hK : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k ρ x‖ ≤ 2 ^ N * (C0 + CN) := by
    calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k ρ x‖
        ≤ 2 ^ N * (1 + ‖x‖ ^ N) * ‖iteratedFDeriv ℝ k ρ x‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le N (norm_nonneg x)) hD
      _ = 2 ^ N * (‖iteratedFDeriv ℝ k ρ x‖ + ‖x‖ ^ N * ‖iteratedFDeriv ℝ k ρ x‖) := by ring
      _ ≤ 2 ^ N * (C0 + CN) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 (hCN x)) (pow_nonneg (by norm_num) N)
  have hpos : 0 < (1 + ‖x‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos,
    mul_comm]
  exact hK

/-- Gradient of a `DecayAll` function. -/
theorem decayAll_gradient' {N : ℝ} {ρ : Pos d → ℝ} (hρ : DecayAll N ρ) : DecayAll N (gradient ρ) := by
  have he : gradient ρ = (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ ρ := rfl
  have hc' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ρ) := hρ.1.fderiv_right (by simp)
  refine ⟨?_, fun j => ?_⟩
  · rw [he]; exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hc'
  · obtain ⟨C, hC⟩ := hρ.2 (j + 1)
    refine ⟨C, fun y => ?_⟩
    rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
    exact hC y

/-- The coordinate derivative `ρ_I := D^mρ(·)[b ∘ I]` inherits rapid decrease. -/
theorem rapid_coord {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) {m : ℕ}
    (e : Fin m → Pos d) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k (fun y => iteratedFDeriv ℝ m ρ y e) x‖ ≤ C := by
  intro k L
  obtain ⟨C, hC⟩ := hdec (k + m) L
  obtain ⟨A, hA0, hAb⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => iteratedFDeriv ℝ m ρ y e) x‖ ≤ A * ‖iteratedFDeriv ℝ (k + m) ρ x‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, fun x => norm_iteratedFDeriv_coord_le hρ e k x⟩
  refine ⟨A * C, fun x => ?_⟩
  calc ‖x‖ ^ L * ‖iteratedFDeriv ℝ k (fun y => iteratedFDeriv ℝ m ρ y e) x‖
      ≤ ‖x‖ ^ L * (A * ‖iteratedFDeriv ℝ (k + m) ρ x‖) :=
        mul_le_mul_of_nonneg_left (hAb x) (by positivity)
    _ = A * (‖x‖ ^ L * ‖iteratedFDeriv ℝ (k + m) ρ x‖) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left (hC x) hA0

/-- §11(c3), CONDITIONAL on `hL3T` (the long-interval L3; owner A). -/
theorem topAvg_le_of_hL3T {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hL3T : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M T : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ T →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C * (1 + τ ^ (-σ)) * Mamp * B) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ (m : ℕ) (M T A0 A1 : ℝ), 0 ≤ A0 → 0 ≤ A1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ T →
      ∀ w : Pos d → Pos d, ContDiff ℝ 2 w →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
      ∀ a : Fin m → Pos d → Pos d, (∀ j, ContDiff ℝ 1 (a j)) → (∀ j v, ‖a j v‖ ≤ A0) →
        (∀ j v, ‖fderiv ℝ (a j) v‖ ≤ A1) →
      ∀ y : Pos d → Pos d, ContDiff ℝ 1 y → ∀ My : ℝ,
        (∀ v, ‖y v‖ + ‖fderiv ℝ y v‖ ≤ My * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
      ∀ ρ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
        (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
      ∀ Bρ : ℝ, (∀ (I : Fin m → Fin d) x, |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ Bρ) →
        (∀ I : Fin m → Fin d, ∫ x, |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ Bρ) →
        |∫ v, inner ℝ (y v)
            (iteratedFDeriv ℝ m (fun x => -conv (rieszPotential s) (gradient ρ) x) (w v)
              (fun j => a j v))| ≤ C * (1 + τ ^ (-σ)) * My * Bρ := by
  obtain ⟨σ, hσ0, hσ1, hL⟩ := hL3T
  refine ⟨σ, hσ0, hσ1, fun m M T A0 A1 hA0 hA1 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hL M T
  set K : ℝ := A0 ^ m + m * A0 ^ (m - 1) * A1 with hK
  have hK0 : 0 ≤ K := by positivity
  set nI : ℝ := (Fintype.card (Fin m → Fin d) : ℝ) with hnI
  have hnI0 : 0 ≤ nI := Nat.cast_nonneg _
  refine ⟨nI * C * K, by positivity, fun τ hτ hτT w hw hDw hD2w a ha haA0 haA1 y hy My hyM ρ hρ
    hdec Bρ hBs hB1 => ?_⟩
  -- kernel data
  have hd := one_le_d hs
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel (d := d) hs
  have hgm := measurable_rieszPotential (d := d) s
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hNd : (d : ℝ) < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hρD : DecayAll ((d + 2 : ℕ) : ℝ) ρ := decayAll_of_rapid hρ hdec (d + 2)
  obtain ⟨Kf, -, hKf⟩ := norm_conv_rieszPotential_le hs hN
  -- per multi-index objects
  set ρI : (Fin m → Fin d) → Pos d → ℝ :=
    fun I x => iteratedFDeriv ℝ m ρ x (fun j => eb d (I j)) with hρI
  set GI : (Fin m → Fin d) → Pos d → Pos d :=
    fun I x => -conv (rieszPotential s) (gradient (ρI I)) x with hGI
  set cI : (Fin m → Fin d) → Pos d → ℝ :=
    fun I v => ∏ j, inner ℝ (eb d (I j)) (a j v) with hcI
  set amp : (Fin m → Fin d) → Pos d → Pos d := fun I v => cI I v • y v with hamp
  have hρIs : ∀ I, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρI I) := fun I => contDiff_coord hρ _
  have hρIr : ∀ I, ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k (ρI I) x‖ ≤ C' :=
    fun I => rapid_coord hρ hdec _
  have hρID : ∀ I, DecayAll ((d + 2 : ℕ) : ℝ) (ρI I) :=
    fun I => decayAll_of_rapid (hρIs I) (hρIr I) (d + 2)
  have hgrad : ∀ I, DecayAll ((d + 2 : ℕ) : ℝ) (gradient (ρI I)) := fun I => decayAll_gradient' (hρID I)
  have hGsup : ∀ I, ∃ S : ℝ, ∀ x, ‖GI I x‖ ≤ S := by
    intro I
    obtain ⟨CG, hCG⟩ := (hgrad I).bound
    refine ⟨Kf * CG, fun x => ?_⟩
    simp only [hGI, norm_neg]
    exact hKf (hgrad I) (integral_gradient_eq_zero hNd (hρID I)) hCG x
  have hGc : ∀ I, Continuous (GI I) := fun I =>
    (contDiff_conv hd hgm hβ hc hg hN (hgrad I)).continuous.neg
  -- the coefficients
  have hcoef : ∀ I, ContDiff ℝ 1 (cI I) ∧ (∀ v, |cI I v| ≤ A0 ^ m) ∧
      ∀ v, ‖fderiv ℝ (cI I) v‖ ≤ m * A0 ^ (m - 1) * A1 := by
    intro I
    refine prod_C1 hA0 hA1 m (fun j v => inner ℝ (eb d (I j)) (a j v))
      (fun j => contDiff_const.inner ℝ (ha j)) (fun j v => ?_) (fun j v => ?_)
    · calc |inner ℝ (eb d (I j)) (a j v)| ≤ ‖eb d (I j)‖ * ‖a j v‖ := abs_real_inner_le_norm _ _
        _ = ‖a j v‖ := by rw [(eb d).norm_eq_one (I j), one_mul]
        _ ≤ A0 := haA0 j v
    · have hda : DifferentiableAt ℝ (a j) v := (ha j).differentiable (by norm_num) v
      have hfd : HasFDerivAt (fun v => inner ℝ (eb d (I j)) (a j v))
          ((innerSL ℝ (eb d (I j))).comp (fderiv ℝ (a j) v)) v :=
        (innerSL ℝ (eb d (I j))).hasFDerivAt.comp v hda.hasFDerivAt
      rw [hfd.fderiv]
      calc ‖(innerSL ℝ (eb d (I j))).comp (fderiv ℝ (a j) v)‖
          ≤ ‖innerSL ℝ (eb d (I j))‖ * ‖fderiv ℝ (a j) v‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖fderiv ℝ (a j) v‖ := by rw [innerSL_apply_norm, (eb d).norm_eq_one (I j), one_mul]
        _ ≤ A1 := haA1 j v
  have hampC : ∀ I, ContDiff ℝ 1 (amp I) := fun I => (hcoef I).1.smul hy
  have hampB : ∀ I v, ‖amp I v‖ + ‖fderiv ℝ (amp I) v‖ ≤ K * My * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
    intro I v
    obtain ⟨hc1, hcb, hcd⟩ := hcoef I
    have hdc : DifferentiableAt ℝ (cI I) v := hc1.differentiable (by norm_num) v
    have hdy : DifferentiableAt ℝ y v := hy.differentiable (by norm_num) v
    have hfd := (hdc.hasFDerivAt.smul hdy.hasFDerivAt).fderiv
    have e1 : ‖amp I v‖ = |cI I v| * ‖y v‖ := by simp only [hamp, norm_smul, Real.norm_eq_abs]
    have e2 : ‖fderiv ℝ (amp I) v‖ ≤ |cI I v| * ‖fderiv ℝ y v‖ + ‖fderiv ℝ (cI I) v‖ * ‖y v‖ := by
      have : fderiv ℝ (amp I) v =
          cI I v • fderiv ℝ y v + (fderiv ℝ (cI I) v).smulRight (y v) := hfd
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    have hy0 := norm_nonneg (y v)
    have hDy0 := norm_nonneg (fderiv ℝ y v)
    have hm1 : |cI I v| * ‖y v‖ ≤ A0 ^ m * ‖y v‖ := mul_le_mul_of_nonneg_right (hcb v) hy0
    have hm2 : |cI I v| * ‖fderiv ℝ y v‖ ≤ A0 ^ m * ‖fderiv ℝ y v‖ :=
      mul_le_mul_of_nonneg_right (hcb v) hDy0
    have hm3 : ‖fderiv ℝ (cI I) v‖ * ‖y v‖ ≤ (m * A0 ^ (m - 1) * A1) * ‖y v‖ :=
      mul_le_mul_of_nonneg_right (hcd v) hy0
    have hm4 : A0 ^ m * ‖fderiv ℝ y v‖ ≤ K * ‖fderiv ℝ y v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ hDy0
      have : 0 ≤ (m : ℝ) * A0 ^ (m - 1) * A1 := by positivity
      linarith
    calc ‖amp I v‖ + ‖fderiv ℝ (amp I) v‖ ≤ K * (‖y v‖ + ‖fderiv ℝ y v‖) := by
          rw [e1]; nlinarith
      _ ≤ K * (My * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := mul_le_mul_of_nonneg_left (hyM v) hK0
      _ = K * My * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by ring
  -- integrability of each summand
  have hint : ∀ I, Integrable (fun v => inner ℝ (amp I v) (GI I (w v))) := by
    intro I
    obtain ⟨S, hS⟩ := hGsup I
    have hampi : Integrable (amp I) := by
      refine (integrable_vweight (d := d)).const_mul (K * My) |>.mono'
        (hampC I).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
      have := hampB I v
      linarith [norm_nonneg (fderiv ℝ (amp I) v)]
    refine (hampi.norm.mul_const S).mono'
      (((hampC I).continuous.inner ((hGc I).comp hw.continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hS _) (norm_nonneg _))
  -- each summand by L3
  have hterm : ∀ I, |∫ v, inner ℝ (amp I v) (GI I (w v))| ≤ C * (1 + τ ^ (-σ)) * (K * My) * Bρ :=
    fun I => hC τ hτ hτT w (amp I) hw (hampC I) hDw hD2w (K * My) (hampB I) (ρI I) (hρIs I)
      (hρIr I) Bρ (hBs I) (hB1 I)
  -- assemble
  have hexp : (fun v => inner ℝ (y v) (iteratedFDeriv ℝ m
      (fun x => -conv (rieszPotential s) (gradient ρ) x) (w v) (fun j => a j v))) =
      fun v => ∑ I, inner ℝ (amp I v) (GI I (w v)) := by
    funext v
    rw [inner_apply_eq_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [iteratedFDeriv_negConv_gradient_apply hd hgm hβ hc hg hN hρD m (w v)]
  rw [hexp, integral_finsetSum Finset.univ (fun I _ => hint I)]
  calc |∑ I, ∫ v, inner ℝ (amp I v) (GI I (w v))|
      ≤ ∑ I : Fin m → Fin d, |∫ v, inner ℝ (amp I v) (GI I (w v))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I : Fin m → Fin d, C * (1 + τ ^ (-σ)) * (K * My) * Bρ := Finset.sum_le_sum fun I _ => hterm I
    _ = nI * C * K * (1 + τ ^ (-σ)) * My * Bρ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnI]; ring

end KineticRiesz.Impl.LaneD.TopAvg
