module

public import KineticRiesz.Impl.LaneA.LocalFlowReg
public import KineticRiesz.Impl.LaneA.LocalFlowFlow
public import KineticRiesz.Impl.LaneA.LocalFlowLiouville
public import KineticRiesz.Impl.LaneH.MollKernelField
public import KineticRiesz.Impl.LaneD.JointCont

/-!
# lem:local, node L4 step 1: set up one regularised family member (lane D)

Source: proof of lem:local, l.9640-9660 (the regularised characteristic system). Consider a solution `Φ` of the
regularised equation with kernel `W = mollKernel s χ` and the transported density `fe t ∘ Φ t = f₀`.
`l4_setup` turns them into the flow data used by the L4 estimates:
- the field `H t p = (p.2, κ • F_t(p.1))`, with `F_t = rieszFieldSmooth s (mollPhase χ (fe t))`, is an
  `IsSmoothBddField`;
- `Φ` is its flow (`flow_smooth`), together with inverse, smoothness, joint continuity, the variational identities and
  bounds;
- `fe t = f₀ ∘ (Φ t)⁻¹`, and `Φ t` preserves measure.

Inputs used: A's `regFlow` (uniqueness and smoothness of the field), `flow_smooth`, `kinFlow_measurePreserving`, and
H's `mollKernel_smooth` and `mollKernel_field`. The hypothesis `hmom` (first moment of `f₀`) is used only for `s = 0`.
It holds for both `hreg` classes, and it is discharged at the use site.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Setup

open KineticRiesz.LaneA.LocalFlow KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.Impl.LaneD.JointCont

variable {d : ℕ}

/-- The regularised kinetic field with kernel `W` along `Φ`. -/
@[expose] noncomputable def regField (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) (p : Phase d) : Phase d :=
  (p.2, κ • ∫ z', f₀ z' • W (p.1 - (Φ t z').1))

theorem regField_bound {W : Pos d → Pos d} {C0 : ℝ} (hC0 : ∀ x, ‖W x‖ ≤ C0) {f₀ : Phase d → ℝ}
    (hf₀ : Integrable f₀) (κ : ℝ) (Φ : ℝ → Phase d → Phase d) (t : ℝ) (x : Pos d) :
    ‖κ • ∫ z', f₀ z' • W (x - (Φ t z').1)‖ ≤ |κ| * (C0 * ∫ z', ‖f₀ z'‖) := by
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf₀.norm.const_mul C0) (ae_of_all _ fun z' => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC0 _) (norm_nonneg _)

/-- Position moment along a kinetic flow with bounded force. -/
theorem norm_flow_fst_le {Bd : ℝ} {H : ℝ → Phase d → Phase d}
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2)) (hH1 : ∀ t p, (H t p).1 = p.2)
    (hH2 : ∀ t p, ‖(H t p).2‖ ≤ Bd) {Y : ℝ → Phase d → Phase d}
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) (t : ℝ) (z : Phase d) :
    ‖(Y t z).1‖ ≤ ‖z.1‖ + (‖z.2‖ + |t| * Bd) * |t| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => H u (Y u z)) volume a b := fun a b =>
    (hHc.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable
      a b
  have hfst : ∀ u, (Y u z).1 = z.1 + ∫ r in (0 : ℝ)..u, (Y r z).2 := fun u => by
    have h := congrArg Prod.fst (hY u z)
    rw [Prod.fst_add] at h
    have hc := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hint 0 u)
    simp only [ContinuousLinearMap.coe_fst', hH1] at hc
    rw [h, hc]
  have hsnd : ∀ u, (Y u z).2 = z.2 + ∫ r in (0 : ℝ)..u, (H r (Y r z)).2 := fun u => by
    have h := congrArg Prod.snd (hY u z)
    rw [Prod.snd_add] at h
    have hc := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hint 0 u)
    simp only [ContinuousLinearMap.coe_snd'] at hc
    rw [h, hc]
  have hBd : 0 ≤ Bd := (norm_nonneg _).trans (hH2 0 0)
  have h2 : ∀ u ∈ uIoc (0 : ℝ) t, ‖(Y u z).2‖ ≤ ‖z.2‖ + |t| * Bd := by
    intro u hu
    have hut : |u| ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [uIoc_of_le ht] at hu
        rw [abs_of_pos hu.1, abs_of_nonneg ht]; exact hu.2
      · rw [uIoc_of_ge ht] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos ht]; linarith [hu.1]
    rw [hsnd u]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hH2 r _).trans ?_
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right hut hBd
  rw [hfst t]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rwa [sub_zero] at this

/-- **L4 step 1.** A solution of the regularised characteristic system is the smooth flow of the
`IsSmoothBddField` `(p.2, κ • rieszFieldSmooth s (mollPhase χ (fe t)) p.1)`, which carries all of `flow_smooth`.
Moreover `fe t = f₀ ∘ (Φ t)⁻¹` and `Φ t` preserves measure. -/
theorem l4_setup {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {χ : Pos d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {f₀ : Phase d → ℝ}
    (hf₀ : Integrable f₀) (hmom : s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) (κ : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1)))
    {fe : ℝ → Phase d → ℝ} (hfe : ∀ t z, fe t (Φ t z) = f₀ z) :
    ∃ Yi : ℝ → Phase d → Phase d,
      IsSmoothBddField (fun t (p : Phase d) => (p.2, κ • rieszFieldSmooth s (mollPhase χ (fe t)) p.1)) ∧
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (mollPhase χ (fe u)) (Φ u z).1)) ∧
      (∀ t, Function.LeftInverse (Yi t) (Φ t) ∧ Function.RightInverse (Yi t) (Φ t)) ∧
      (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ t) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
      (∀ j : ℕ, Continuous (fun p : ℝ × Phase d => iteratedFDeriv ℝ j (Φ p.1) p.2)) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t z, fderiv ℝ (Φ t) z = ContinuousLinearMap.id ℝ (Phase d) +
        ∫ u in (0 : ℝ)..t, (fderiv ℝ (fun p : Phase d =>
          (p.2, κ • rieszFieldSmooth s (mollPhase χ (fe u)) p.1)) (Φ u z)).comp (fderiv ℝ (Φ u) z)) ∧
      (∀ (T : ℝ) (j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ z,
        ‖iteratedFDeriv ℝ j (Φ t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C) ∧
      (∀ t, fe t = f₀ ∘ Yi t) ∧
      (∀ t, MeasurePreserving (Φ t) volume volume) := by
  obtain ⟨hW, hWb⟩ := mollKernel_smooth hs hχ hχc
  set W := mollKernel s χ with hWdef
  obtain ⟨Φ₀, hΦ₀c, hΦ₀, huniq0, hH₀⟩ := regFlow hW hWb hf₀ κ
  have hΦe : Φ = Φ₀ := huniq0 Φ hΦc hΦ
  subst hΦe
  set H₀ : ℝ → Phase d → Phase d := regField W f₀ κ Φ with hH₀def
  have hH : IsSmoothBddField H₀ := hH₀
  obtain ⟨Y, Yi, hYeq, hYuniq, hinv, hYs, hYj, hYic, hDY, -, hYb⟩ := flow_smooth hH
  have hYΦ : ∀ t z, Φ t z = Y t z := fun t z =>
    hYuniq z (fun t => Φ t z) (hΦc.comp (continuous_id.prodMk continuous_const)) (fun t => hΦ t z) t
  have hYe : Y = Φ := funext fun t => funext fun z => (hYΦ t z).symm
  subst hYe
  -- the force and its bounds
  obtain ⟨C0, hC0'⟩ := hWb 0
  have hC0 : ∀ x, ‖W x‖ ≤ C0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC0' x
  set Bd : ℝ := |κ| * (C0 * ∫ z', ‖f₀ z'‖) with hBd
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (regField_bound hC0 hf₀ κ Y 0 0)
  have hHc : Continuous (fun p : ℝ × Phase d => H₀ p.1 p.2) := JC.continuous ⟨hH.1, hH.2.1⟩
  obtain ⟨C1, hC1⟩ := hH.2.2 1 le_rfl
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 0)
  have hLipH : ∀ t, LipschitzWith ⟨C1, hC1n⟩ (H₀ t) := fun t =>
    lipschitzWith_of_nnnorm_fderiv_le ((hH.1 t).differentiable (by simp)) fun p => by
      refine NNReal.coe_le_coe.1 ?_
      rw [coe_nnnorm, ← norm_iteratedFDeriv_one]
      exact hC1 t p
  set F : ℝ → Pos d → Pos d := fun u x => (H₀ u (x, 0)).2 with hF
  have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) :=
    continuous_snd.comp (hHc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hFLip : ∀ T : ℝ, ∃ L : NNReal, ∀ t ∈ Icc (-T) T, LipschitzWith L (F t) := fun _ =>
    ⟨⟨C1, hC1n⟩, fun t _ => LipschitzWith.of_dist_le_mul fun x y => by
      have h := (hLipH t).dist_le_mul (x, 0) (y, 0)
      have h1 : dist (F t x) (F t y) ≤ dist (H₀ t (x, 0)) (H₀ t (y, 0)) := by
        rw [Prod.dist_eq (x := H₀ t (x, 0))]; exact le_max_right _ _
      have h2 : dist ((x, 0) : Phase d) (y, 0) = dist x y := by
        rw [Prod.dist_eq]; simp
      rw [h2] at h
      exact h1.trans h⟩
  have hFB : ∀ T : ℝ, ∃ B : NNReal, ∀ t ∈ Icc (-T) T, ∀ x, ‖F t x‖ ≤ B := fun _ =>
    ⟨⟨Bd, hBd0⟩, fun t _ x => regField_bound hC0 hf₀ κ Y t x⟩
  have hmp : ∀ t, MeasurePreserving (Y t) volume volume := fun t =>
    kinFlow_measurePreserving hFc hFLip hFB (fun z => hΦc.comp (continuous_id.prodMk continuous_const))
      (fun t z => hΦ t z) t
  -- the transported density and the field identity
  have hfeq : ∀ t, fe t = f₀ ∘ Yi t := fun t => funext fun w => by
    rw [Function.comp_apply, ← hfe t (Yi t w), (hinv t).2 w]
  have hYit : ∀ t, Continuous (Yi t) := fun t => hYic.comp (continuous_const.prodMk continuous_id)
  have hmomt : ∀ t, s = 0 → Integrable (fun z => f₀ z * ‖(Y t z).1‖) := fun t hs0 => by
    have hb := norm_flow_fst_le (Bd := Bd) hHc (fun _ _ => rfl) (fun u p => regField_bound hC0 hf₀ κ Y u p.1)
      hΦc hYeq t
    refine (((hmom hs0).norm.const_mul (1 + |t|)).add (hf₀.norm.const_mul (t ^ 2 * Bd))).mono'
      (hf₀.aestronglyMeasurable.mul
        ((hΦc.comp (continuous_const.prodMk continuous_id)).fst.norm.aestronglyMeasurable))
      (ae_of_all _ fun z => ?_)
    have hz := hb z
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    simp only [norm_mul, norm_norm, Pi.add_apply]
    have hf := norm_nonneg (f₀ z)
    have hta : |t| * |t| = t ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
    have hk : ‖(Y t z).1‖ ≤ (1 + |t|) * ‖z‖ + t ^ 2 * Bd := by
      nlinarith [abs_nonneg t]
    calc ‖f₀ z‖ * ‖(Y t z).1‖ ≤ ‖f₀ z‖ * ((1 + |t|) * ‖z‖ + t ^ 2 * Bd) :=
          mul_le_mul_of_nonneg_left hk hf
      _ = (1 + |t|) * (‖f₀ z‖ * ‖z‖) + t ^ 2 * Bd * ‖f₀ z‖ := by ring
  have hfield : ∀ t x, κ • ∫ z', f₀ z' • W (x - (Y t z').1) =
      κ • rieszFieldSmooth s (mollPhase χ (fe t)) x := fun t x => by
    rw [hWdef, mollKernel_field hs hχ hχc hf₀ (hmp t) (hYit t).measurable (hinv t).1 (hinv t).2
      (hmomt t) x, hfeq t]
  have hHe : H₀ = fun t (p : Phase d) => (p.2, κ • rieszFieldSmooth s (mollPhase χ (fe t)) p.1) :=
    funext fun t => funext fun p => by
      simp only [hH₀def, regField]
      rw [hfield t p.1]
  rw [hHe] at hH hDY hYeq
  exact ⟨Yi, hH, hYeq, hinv, hYs, hYj, hYic, hDY, hYb, hfeq, hmp⟩

end KineticRiesz.Impl.LaneD.L4Setup
