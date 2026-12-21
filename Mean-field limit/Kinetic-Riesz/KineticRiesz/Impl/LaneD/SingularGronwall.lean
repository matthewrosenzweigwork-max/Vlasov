module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# lem:local, node N1: singular Gronwall inequality (internal helper by lane D)

Source: the proof of lem:local, l.9767-9779 (the order induction, `Y(t) ≤ C_0 + C_1 ∫_0^t
(1+(t-u)^{-σ}) Y(u) du`, with sup-absorption) and l.9822-9837 (the uniqueness estimate for
`b_t`, the same inequality with `C_0 = 0`).

Proof route: absorption in one step, using an exponential weight `e^{-γ(t-a)}` instead of
successive intervals of length `h`. The kernel integral `∫_0^∞ (1 + r^{-σ}) e^{-γ r} dr =
1/γ + γ^{σ-1} Γ(1-σ)` tends to `0` as `γ → ∞`. The source's successive absorption on
`[a, a+h]` gives the same bound. This is a proof-internal helper with no frozen statement.

No measurability of `Y` is assumed. A non-integrable integrand has Bochner integral `0`, and the
comparison `integral_mono_of_nonneg` only needs integrability of the majorant.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Real

namespace KineticRiesz.Impl.LaneD.SingularGronwall

/-- The weighted kernel `(1 + r^{-σ}) e^{-γ r}`. -/
noncomputable def wk (σ γ r : ℝ) : ℝ := (1 + r ^ (-σ)) * exp (-(γ * r))

theorem wk_nonneg {σ γ r : ℝ} (hr : 0 ≤ r) : 0 ≤ wk σ γ r :=
  mul_nonneg (add_nonneg zero_le_one (rpow_nonneg hr _)) (exp_pos _).le

theorem integrableOn_wk {σ γ : ℝ} (hσ1 : σ < 1) (hγ : 0 < γ) :
    IntegrableOn (wk σ γ) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (0 : ℝ) * exp (-γ * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hγ
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-σ) * exp (-γ * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hγ
  refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [wk, Pi.add_apply, rpow_zero, rpow_one, one_mul, neg_mul]
  ring

/-- `∫_0^∞ (1 + r^{-σ}) e^{-γ r} dr = 1/γ + γ^{-(1-σ)} Γ(1-σ)`. -/
theorem integral_wk {σ γ : ℝ} (hσ1 : σ < 1) (hγ : 0 < γ) :
    ∫ r in Ioi 0, wk σ γ r = 1 / γ + γ ^ (-(1 - σ)) * Gamma (1 - σ) := by
  have e1 := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hγ
  have e2 := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - σ) (by linarith) hγ
  have i1 : IntegrableOn (fun t : ℝ => t ^ ((1 : ℝ) - 1) * exp (-(γ * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (by norm_num) one_pos hγ
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [rpow_one]
  have i2 : IntegrableOn (fun t : ℝ => t ^ (1 - σ - 1) * exp (-(γ * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -σ) (p := 1) (by linarith) one_pos hγ
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [rpow_one, neg_mul, show (1 : ℝ) - σ - 1 = -σ by ring]
  have hsplit : (fun r => wk σ γ r) = fun t : ℝ =>
      t ^ ((1 : ℝ) - 1) * exp (-(γ * t)) + t ^ (1 - σ - 1) * exp (-(γ * t)) := by
    funext t
    simp only [wk, sub_self, rpow_zero, show (1 : ℝ) - σ - 1 = -σ by ring]
    ring
  rw [hsplit, integral_add i1 i2, e1, e2, Gamma_one, rpow_one, mul_one, one_div,
    inv_rpow hγ.le, ← rpow_neg hγ.le]

theorem tendsto_integral_wk {σ : ℝ} (hσ1 : σ < 1) :
    Tendsto (fun γ : ℝ => 1 / γ + γ ^ (-(1 - σ)) * Gamma (1 - σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ => 1 / γ) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h2 : Tendsto (fun γ : ℝ => γ ^ (-(1 - σ)) * Gamma (1 - σ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop (y := 1 - σ) (by linarith)).mul_const
      (Gamma (1 - σ))
  simpa only [add_zero] using h1.add h2

/-- There is `γ > 0` with `C1 · ∫_0^∞ (1 + r^{-σ}) e^{-γ r} dr ≤ 1/2`. -/
theorem exists_gamma {σ C1 : ℝ} (hσ1 : σ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ C1 * ∫ r in Ioi 0, wk σ γ r ≤ 1 / 2 := by
  have ht : Tendsto (fun γ : ℝ => C1 * (1 / γ + γ ^ (-(1 - σ)) * Gamma (1 - σ))) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_integral_wk hσ1).const_mul C1
  obtain ⟨γ, hγ1, hγ0⟩ :=
    ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (eventually_gt_atTop 0)).exists
  exact ⟨γ, hγ0, by rw [integral_wk hσ1 hγ0]; exact hγ1.le⟩

/-- The interval integral of the weighted kernel is bounded by the full integral. -/
theorem intervalIntegral_wk_le {σ γ : ℝ} (hσ1 : σ < 1) (hγ : 0 < γ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T, wk σ γ r ≤ ∫ r in Ioi 0, wk σ γ r := by
  rw [intervalIntegral.integral_of_le hT]
  refine setIntegral_mono_set (integrableOn_wk hσ1 hγ) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => wk_nonneg hr.le)

theorem intervalIntegrable_wk {σ γ : ℝ} (hσ1 : σ < 1) (hγ : 0 < γ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (wk σ γ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_wk hσ1 hγ).mono_set Ioc_subset_Ioi_self

/-- **Singular Gronwall inequality.** For `0 ≤ σ < 1` and `C1 ≥ 0` there is a rate `γ > 0`
(depending only on `σ, C1`) such that every nonnegative function `Y`, bounded on `[a,b]`, with
`Y t ≤ C0 + C1 ∫_a^t (1 + (t-u)^{-σ}) Y u du` on `[a,b]`, satisfies `Y t ≤ 2 C0 e^{γ(t-a)}` on
`[a,b]`. With `C0 = 0` this gives `Y = 0` on `[a,b]`. -/
theorem singular_gronwall {σ C1 : ℝ} (hσ1 : σ < 1) (hC1 : 0 ≤ C1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (a b C0 : ℝ) (Y : ℝ → ℝ), (∀ t ∈ Icc a b, 0 ≤ Y t) →
      (∃ M : ℝ, ∀ t ∈ Icc a b, Y t ≤ M) →
      (∀ t ∈ Icc a b, Y t ≤ C0 + C1 * ∫ u in a..t, (1 + (t - u) ^ (-σ)) * Y u) →
      ∀ t ∈ Icc a b, Y t ≤ 2 * C0 * exp (γ * (t - a)) := by
  obtain ⟨γ, hγ, hγC⟩ := exists_gamma (C1 := C1) hσ1
  refine ⟨γ, hγ, fun a b C0 Y hY0 ⟨M, hM⟩ hY t₀ ht₀ => ?_⟩
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  set J := ∫ r in Ioi 0, wk σ γ r with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun r hr => wk_nonneg (le_of_lt hr)
  -- weighted supremum
  let g : Icc a b → ℝ := fun u => Y u * exp (-(γ * ((u : ℝ) - a)))
  have hbdd : BddAbove (range g) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u, rfl⟩
    have h1 : exp (-(γ * ((u : ℝ) - a))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ.le (sub_nonneg.2 u.2.1)))
    exact (mul_le_of_le_one_right (hY0 u u.2) h1).trans (hM u u.2)
  have : Nonempty (Icc a b) := ⟨⟨a, haI⟩⟩
  set S := ⨆ u, g u with hS
  have hgS : ∀ u (hu : u ∈ Icc a b), Y u * exp (-(γ * (u - a))) ≤ S :=
    fun u hu => le_ciSup hbdd ⟨u, hu⟩
  have hS0 : 0 ≤ S :=
    (mul_nonneg (hY0 a haI) (exp_pos _).le).trans (hgS a haI)
  have hYS : ∀ u (hu : u ∈ Icc a b), Y u ≤ S * exp (γ * (u - a)) := by
    intro u hu
    have := mul_le_mul_of_nonneg_right (hgS u hu) (exp_pos (γ * (u - a))).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  -- C0 ≥ 0 from t = a
  have hC0 : 0 ≤ C0 := by
    have := hY a haI
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at this
    exact (hY0 a haI).trans this
  -- integral bound
  have hint : ∀ t ∈ Icc a b, ∫ u in a..t, (1 + (t - u) ^ (-σ)) * Y u ≤
      S * exp (γ * (t - a)) * J := by
    intro t ht
    have hat : a ≤ t := ht.1
    have hmaj : IntervalIntegrable (fun u => S * exp (γ * (t - a)) * wk σ γ (t - u)) volume a t := by
      have h0 := (intervalIntegrable_wk hσ1 hγ (sub_nonneg.2 hat)).comp_sub_left t
      simp only [sub_sub_cancel, sub_zero] at h0
      exact (h0.symm.const_mul (S * exp (γ * (t - a))))
    calc ∫ u in a..t, (1 + (t - u) ^ (-σ)) * Y u
        ≤ ∫ u in a..t, S * exp (γ * (t - a)) * wk σ γ (t - u) := by
          rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
          refine integral_mono_of_nonneg ?_ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1
            hmaj) ?_
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
            have huI : u ∈ Icc a b := ⟨hu.1.le, hu.2.trans ht.2⟩
            exact mul_nonneg (add_nonneg zero_le_one (rpow_nonneg (sub_nonneg.2 hu.2) _))
              (hY0 u huI)
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
            have huI : u ∈ Icc a b := ⟨hu.1.le, hu.2.trans ht.2⟩
            have hk : 0 ≤ 1 + (t - u) ^ (-σ) :=
              add_nonneg zero_le_one (rpow_nonneg (sub_nonneg.2 hu.2) _)
            calc (1 + (t - u) ^ (-σ)) * Y u ≤ (1 + (t - u) ^ (-σ)) * (S * exp (γ * (u - a))) :=
                  mul_le_mul_of_nonneg_left (hYS u huI) hk
              _ = S * exp (γ * (t - a)) * wk σ γ (t - u) := by
                  simp only [wk]
                  rw [show γ * (u - a) = γ * (t - a) + -(γ * (t - u)) by ring, exp_add]
                  ring
      _ = S * exp (γ * (t - a)) * ∫ r in (0 : ℝ)..(t - a), wk σ γ r := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
            (wk σ γ) t, sub_self]
      _ ≤ S * exp (γ * (t - a)) * J :=
          mul_le_mul_of_nonneg_left (intervalIntegral_wk_le hσ1 hγ (sub_nonneg.2 hat))
            (mul_nonneg hS0 (exp_pos _).le)
  -- absorption
  have hSle : S ≤ C0 + S / 2 := by
    refine ciSup_le fun u => ?_
    obtain ⟨u, hu⟩ := u
    show Y u * exp (-(γ * (u - a))) ≤ C0 + S / 2
    have hE : exp (-(γ * (u - a))) * exp (γ * (u - a)) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have hE1 : exp (-(γ * (u - a))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ.le (sub_nonneg.2 hu.1)))
    have hEp : 0 ≤ exp (-(γ * (u - a))) := (exp_pos _).le
    calc Y u * exp (-(γ * (u - a)))
        ≤ (C0 + C1 * (S * exp (γ * (u - a)) * J)) * exp (-(γ * (u - a))) :=
          mul_le_mul_of_nonneg_right ((hY u hu).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hint u hu) hC1))) hEp
      _ = C0 * exp (-(γ * (u - a))) + S * (C1 * J) * (exp (-(γ * (u - a))) * exp (γ * (u - a))) :=
          by ring
      _ ≤ C0 * 1 + S * (1 / 2) * 1 := by
          rw [hE]
          exact add_le_add (mul_le_mul_of_nonneg_left hE1 hC0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγC hS0) zero_le_one)
      _ = C0 + S / 2 := by ring
  have hS2 : S ≤ 2 * C0 := by linarith
  calc Y t₀ ≤ S * exp (γ * (t₀ - a)) := hYS t₀ ht₀
    _ ≤ 2 * C0 * exp (γ * (t₀ - a)) := mul_le_mul_of_nonneg_right hS2 (exp_pos _).le

/-- The homogeneous case: `Y ≤ C1 ∫_a^t (1 + (t-u)^{-σ}) Y` with `Y ≥ 0` bounded forces `Y = 0`. -/
theorem singular_gronwall_zero {σ C1 : ℝ} (hσ1 : σ < 1) (hC1 : 0 ≤ C1) (a b : ℝ) (Y : ℝ → ℝ)
    (hY0 : ∀ t ∈ Icc a b, 0 ≤ Y t) (hM : ∃ M : ℝ, ∀ t ∈ Icc a b, Y t ≤ M)
    (hY : ∀ t ∈ Icc a b, Y t ≤ C1 * ∫ u in a..t, (1 + (t - u) ^ (-σ)) * Y u) :
    ∀ t ∈ Icc a b, Y t = 0 := by
  obtain ⟨γ, -, hG⟩ := singular_gronwall hσ1 hC1
  intro t ht
  have := hG a b 0 Y hY0 hM (fun t ht => by simpa using hY t ht) t ht
  simp only [mul_zero, zero_mul] at this
  exact le_antisymm this (hY0 t ht)

end KineticRiesz.Impl.LaneD.SingularGronwall
