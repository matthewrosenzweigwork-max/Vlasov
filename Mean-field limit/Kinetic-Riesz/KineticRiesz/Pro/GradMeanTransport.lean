module

public import KineticRiesz.Pro.GradMeanCutoff
public import KineticRiesz.Impl.LaneC.PropGradientFinePairAux
public import KineticRiesz.Impl.LaneC.ShiftsJ

/-!
# Weighted estimates in the terminal coordinates, manuscript 2650–2652

The regularized score enters at time u, whereas the velocity change acts at time t.
Work in the u coordinates for the mean value inequality, then pull it back.
The translation argument extends the argument of LaneAG.G8P0Lipschitz to
arbitrary bounded phase translations and uses the full shear at time u.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Pointwise transport. The pushforward hypothesis alone is measure-theoretic.
We use characteristic transport along Φ and the two-time inverse. -/
theorem density_at_flow (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (c : Phase d) :
    f u (flowAt Zf u t c) = f t c := by
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr
    linarith
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hm := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  have he := KineticRiesz.LaneA.charFlow_transport_eq hL hB hm hsol.flow_zero hsol.flow_ode
    (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward
  have h0 : (0 : ℝ) ∈ Icc 0 (T : ℝ) := ⟨le_rfl, T.2⟩
  set z := flowAt Zf 0 t c
  have hc : Φ t z = c := by
    have h := flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ ht h0 z
    rw [hsol.flow_zero] at h
    exact h.symm.trans ((flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ).1 0 h0 t ht c)
  have h := flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ hu ht z
  rw [hc] at h
  rw [h, he u hu, ← he t ht, hc]

theorem shear_compare (hw : IsAdmissibleWeight w) (T : ℝ≥0) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ y v : Phase d, ‖v‖ ≤ R →
      shearWeight w u (y + v) ≤ D * shearWeight w u y := by
  obtain ⟨C, hC, hc⟩ := KineticRiesz.Impl.LaneA.ForceC1.weight_harnack hw
  refine ⟨Real.exp (C * (R + T * R)), Real.exp_pos _, fun u hu y v hv => ?_⟩
  have h1 : ‖v.1‖ ≤ R := (norm_fst_le v).trans hv
  have h2 : ‖v.2‖ ≤ R := (norm_snd_le v).trans hv
  have h3 : ‖((v.1 - u • v.2, v.2) : Phase d)‖ ≤ R + T * R := by
    refine norm_prod_le_iff.2 ⟨(norm_sub_le _ _).trans (add_le_add h1 ?_), ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_mul hu.2 h2 (norm_nonneg _) T.2
    · exact h2.trans (le_add_of_nonneg_right (mul_nonneg T.2 ((norm_nonneg _).trans hv)))
  have h4 := hc (y.1 - u • y.2, y.2) (v.1 - u • v.2, v.2)
  unfold shearWeight
  rw [Prod.fst_add, Prod.snd_add, smul_add, add_sub_add_comm]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hw.1 _).le)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hC)

/-- Extend the almost everywhere bound on the derivative first along translations
and then to every base point by continuity. No line is assumed to avoid an exceptional set. -/
theorem translated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ω : Phase d → ℝ} (hωc : Continuous ω) (hω : ∀ z, 0 ≤ ω z)
    {R D : ℝ} (hD : 0 ≤ D) (hcomp : ∀ y v, ‖v‖ ≤ R → ω (y + v) ≤ D * ω y)
    {p : Phase d → E} {C : ℝ} (hC : 0 ≤ C) (hpc : Continuous p)
    (hpL : ∀ r : ℝ, ∃ k : ℝ≥0, LipschitzOnWith k p (closedBall 0 r))
    (hpd : ∀ᵐ z, DifferentiableAt ℝ p z) (hpm : ∀ᵐ z, ‖fderiv ℝ p z‖ ≤ C * ω z)
    {x y : Phase d} (hxy : ‖x - y‖ ≤ R) :
    ‖p x - p y‖ ≤ C * D * ω x * ‖x - y‖ := by
  have := phase_isAddHaar (d := d)
  set v := y - x
  have hv : ‖v‖ ≤ R := (norm_sub_rev _ _).le.trans hxy
  obtain ⟨ε₀, -, hmv⟩ := exists_eps_ae_mean_value (volume : Measure (Phase d)) (F := E)
  have hmv' := hmv (fun _ => v) 0 (LipschitzWith.const _) zero_le p (fun z => C * ω z)
    hpL (measurable_const.mul hωc.measurable) hpd hpm
  have h : ∀ z, ‖p (z + v) - p z‖ ≤ C * D * ω z * ‖v‖ := by
    refine fun z => Glaeser.le_of_ae_le_on_open (μ := volume) isOpen_univ
      (g := fun z => ‖p (z + v) - p z‖) (h := fun z => C * D * ω z * ‖v‖)
      ((hpc.comp (continuous_id.add continuous_const)).sub hpc).norm
      ((continuous_const.mul hωc).mul continuous_const) ?_ z (mem_univ _)
    filter_upwards [hmv'] with a ha
    intro _
    have hnn : 0 ≤ C * D * ω a * ‖v‖ := mul_nonneg (mul_nonneg (mul_nonneg hC hD)
      (hω a)) (norm_nonneg _)
    refine (ENNReal.ofReal_le_ofReal_iff hnn).1 (ha.trans ?_)
    calc ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (C * ω (a + s • v) * ‖v‖)
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (C * D * ω a * ‖v‖) := by
          refine setLIntegral_mono measurable_const (fun s hs => ENNReal.ofReal_le_ofReal ?_)
          have hsv : ‖s • v‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hv
          rw [mul_assoc C D]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcomp _ _ hsv) hC) (norm_nonneg _)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h' := h x
  dsimp [v] at h'
  rw [add_sub_cancel, norm_sub_rev y x, norm_sub_rev (p y) (p x)] at h'
  exact h'

#print axioms density_at_flow
#print axioms shear_compare
#print axioms translated

end KineticRiesz.Pro.GradMean
