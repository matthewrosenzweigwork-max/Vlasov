module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPairForce

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Cauchy estimate comparing two actual approximants to one rough datum;
both error terms are controlled by the same L¹ radius. -/
theorem uniform_pair_stab (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s + 1 < d)
    {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν, KineticRiesz.Impl.IntFlow.slabLip g ν) < ⊤)
    {T : ℝ} (R L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F G : Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d},
      IsProbDensity F → IsProbDensity G →
      IsRieszCharSol s F T Φ → IsRieszCharSol s G T Ψ →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity G Ψ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity g Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity g Ψ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity G Ψ t).map Prod.fst))) →
      ∀ δ : ℝ, 0 < δ → (∫ z, |g z - F z|) ≤ δ →
        (∫ z, |g z - G z|) ≤ δ → ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
        ‖Φ t z - Ψ t z‖ ≤ C * δ ^ (1 - (s + 1) / d) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Cs,hCs0,hCs⟩ := uniform_pair_force hd hs0 hs1 hg hsup hlipg (T := T) R L
  set K := 1 + Cs with hKdef
  have hK0 : 0 ≤ K := by positivity
  set C := 2 * (1 + |T| * Cs) * Real.exp (K * |T|) with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro F G Φ Φ' hf₀ hF₀ h h' hR hLip hLip' δ hδ hδF hδG t ht z
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hTabs : T ≤ |T| := le_abs_self T
  set β := 1 - (s + 1) / d with hβdef
  set η := δ ^ β with hηdef
  have hη : 0 < η := Real.rpow_pos_of_pos hδ _
  have hBf := field_bound_sol hd1 hs0 hs1 h (X5c.mass_le_one hf₀) (fun u hu => (hR u hu).1)
  have hBF := field_bound_sol hd1 hs0 hs1 h' (X5c.mass_le_one hF₀) (fun u hu => (hR u hu).2.1)
  obtain ⟨hle, hcont, hD0, hDnn⟩ :=
    dispSup_props h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq hBf hBF hT
  set a := η * (1 + T * Cs) with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  set Dη : ℝ → ℝ := fun u => dispSup Φ Φ' u + η with hDηdef
  have hDηc : ContinuousOn Dη (Icc 0 T) := hcont.add continuousOn_const
  have hDη0 : Dη 0 ≤ a := by
    simp only [hDηdef, hD0, zero_add, hadef]
    have : 0 ≤ η * (T * Cs) := by positivity
    nlinarith
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T, Dη τ ≤ a + ∫ u in (0 : ℝ)..τ, K * Dη u := by
    intro τ hτ
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hDc : ContinuousOn Dη (Icc 0 τ) := hDηc.mono hsub
    have hgi : IntervalIntegrable (fun u => Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact continuousOn_const.mul (continuousOn_const.add hDc)
    have hDi : IntervalIntegrable (fun u => dispSup Φ Φ' u + Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hcont.mono hsub).add (continuousOn_const.mul (continuousOn_const.add hDc))
    have hKi : IntervalIntegrable (fun u => K * Dη u + Cs * η) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hDc).add continuousOn_const
    have hstep := dispSup_le_integral h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq
      hBf hBF hτ hgi (fun u hu w => by
        have hu' := hsub hu
        have hpos : 0 < Dη u := by simp only [hDηdef]; linarith [hDnn u hu']
        have hdisp : ∀ w', ‖Φ u w' - Φ' u w'‖ ≤ Dη u := fun w' =>
          (hle u hu' w').trans (by simp only [hDηdef]; linarith)
        exact hCs hf₀ hF₀ h h' hR hLip hLip' u hu' δ hδ hδF hδG (Dη u)
          hpos hdisp _ _ ((norm_fst_le _).trans (hdisp w)))
    have hmono : ∫ u in (0 : ℝ)..τ, (dispSup Φ Φ' u + Cs * (η + Dη u)) ≤
        ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) := by
      refine intervalIntegral.integral_mono_on hτ.1 hDi hKi (fun u hu => ?_)
      have h2 : dispSup Φ Φ' u ≤ Dη u := by simp only [hDηdef]; linarith
      rw [hKdef]; nlinarith
    have hsplit : ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) =
        (∫ u in (0 : ℝ)..τ, K * Dη u) + τ * (Cs * η) := by
      rw [intervalIntegral.integral_add
        (by refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hτ.1]
            exact continuousOn_const.mul hDc) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hτm : τ * (Cs * η) ≤ T * Cs * η := by
      have : 0 ≤ Cs * η := by positivity
      nlinarith [hτ.2]
    show dispSup Φ Φ' τ + η ≤ a + _
    rw [hadef]; nlinarith
  have hfin := lt_gronwall hK0 (show a < 2 * a by linarith) hDηc hDη0 hineq t ht
  have hexp : Real.exp (K * t) ≤ Real.exp (K * |T|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hTabs) hK0)
  have hT'' : 1 + T * Cs ≤ 1 + |T| * Cs := by nlinarith
  calc ‖Φ t z - Φ' t z‖ ≤ dispSup Φ Φ' t := hle t ht z
    _ ≤ Dη t := by simp only [hDηdef]; linarith
    _ ≤ 2 * a * Real.exp (K * t) := hfin.le
    _ ≤ C * η := by
        rw [hCdef, hadef]
        have : 0 ≤ 1 + T * Cs := by positivity
        have he : 0 ≤ Real.exp (K * t) := (Real.exp_pos _).le
        calc 2 * (η * (1 + T * Cs)) * Real.exp (K * t)
            ≤ 2 * (η * (1 + |T| * Cs)) * Real.exp (K * |T|) := by gcongr
          _ = _ := by ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
