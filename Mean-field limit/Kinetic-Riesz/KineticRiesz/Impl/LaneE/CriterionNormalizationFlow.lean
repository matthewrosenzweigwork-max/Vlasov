module

public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.ForceCont
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.IntFlowInv
public import KineticRiesz.Impl.LaneB.Glaeser

/-!
# prop:criterion #normalization: flow facts for the characteristics of the `T_*` class

From `IsWeightedCharSol` on `[0,T]` (Lane A's force bounds, transport identity and Lane B's
displacement bound, the staged IntFlow inverse): the force is bounded, Lipschitz and continuous in
time; `Φ_t` has a Lipschitz two-sided inverse `Ψ_t`; `f_t = f₀ ∘ Ψ_t`; `Ψ_t` is within `κ` of the
backward free shear; `|Φ_t y - Φ_{t'} y| ≤ |t - t'| (|v| + κ)`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- Composition of a uniformly Lipschitz, separately continuous field with a continuous path. -/
theorem continuousOn_field_path {E : Type*} [PseudoMetricSpace E] {G : Type*}
    [PseudoMetricSpace G] {F : ℝ → E → G} {X : ℝ → E} {S : Set ℝ} {L : ℝ≥0}
    (hL : ∀ u ∈ S, LipschitzWith L (F u)) (hF : ∀ x, ContinuousOn (fun u => F u x) S)
    (hX : ContinuousOn X S) : ContinuousOn (fun u => F u (X u)) S := by
  intro u₀ hu₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hF (X u₀) u₀ hu₀) _ hε2
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hX u₀ hu₀) (ε / 2 / (L + 1))
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {u} hu hd => ?_⟩
  have hX' := h2 hu (hd.trans_le (min_le_right _ _))
  have hF' := h1 hu (hd.trans_le (min_le_left _ _))
  have hLd : dist (F u (X u)) (F u (X u₀)) ≤ L * dist (X u) (X u₀) :=
    (hL u hu).dist_le_mul _ _
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hLX : (L : ℝ) * dist (X u) (X u₀) ≤ ε / 2 := by
    have : (L : ℝ) * dist (X u) (X u₀) ≤ (L + 1) * (ε / 2 / (L + 1)) :=
      mul_le_mul (by linarith) hX'.le dist_nonneg (by linarith)
    rwa [mul_div_cancel₀ _ (by positivity : (L : ℝ) + 1 ≠ 0)] at this
  calc dist (F u (X u)) (F u₀ (X u₀))
      ≤ dist (F u (X u)) (F u (X u₀)) + dist (F u (X u₀)) (F u₀ (X u₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- The flow facts used by #normalization. -/
theorem flow_package (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ}
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ}
    (hT0 : 0 ≤ T) {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ (L B : ℝ≥0) (Ψ : ℝ → Phase d → Phase d) (Λ κ : ℝ), 0 ≤ Λ ∧ 0 ≤ κ ∧
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f t))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ B) ∧
      (∀ x, ContinuousOn (fun u => vlasovForce K (f u) x) (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, Φ t (Ψ t z) = z ∧ Ψ t (Φ t z) = z) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z z', dist (Ψ t z) (Ψ t z') ≤ Λ * dist z z') ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t z = f₀ (Ψ t z)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Ψ t z - (z.1 - t • z.2, z.2)‖ ≤ κ) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, ∀ y,
        ‖Φ t y - Φ t' y‖ ≤ |t - t'| * (‖y.2‖ + κ)) := by
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hrange; linarith
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hKreg hK hsd hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  have hFc := KineticRiesz.LaneA.weightedCharSol_force_continuousOn hd hKreg hK hsd hw hsol
  set F : ℝ → Pos d → Pos d := fun u => vlasovForce K (f u) with hFdef
  have hode := hsol.flow_ode
  have hpath : ∀ z, ContinuousOn (fun u => Φ u z) (Icc 0 T) := fun z u hu =>
    (hode z u hu).continuousWithinAt
  have hgc : ∀ z, ContinuousOn (fun u => ((Φ u z).2, F u (Φ u z).1)) (Icc 0 T) := fun z =>
    (continuous_snd.comp_continuousOn (hpath z)).prodMk
      (continuousOn_field_path hL hFc (continuous_fst.comp_continuousOn (hpath z)))
  have hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t := fun z t ht =>
    ((hgc z).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1) := by
    intro z t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((hpath z).mono (Icc_subset_Icc_right ht.2)) (fun u hu => ?_) (hint z t ht),
      hsol.flow_zero]
    · abel
    · have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le, hu.2.le.trans ht.2⟩
      exact (hode z u hu').mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
  have hinv := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hL hB hmeas hint heq
  choose! Ψ hΨl hΨr hΨL using hinv
  have htr := KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hode
    (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward
  have hf0 := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf₀ hsol hT0
  set Λ : ℝ := Real.exp ((max 1 L : ℝ≥0) * T)
  set κ : ℝ := B * T + 2 * (B * T * T) + B with hκdef
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : (B : ℝ) * T + 2 * (B * T * T) ≤ κ := by rw [hκdef]; linarith
  have hκ2 : (B : ℝ) * T ≤ κ := by
    rw [hκdef]; have : 0 ≤ 2 * ((B : ℝ) * T * T) := by positivity
    linarith
  have hκ3 : (B : ℝ) ≤ κ := by
    rw [hκdef]; have : 0 ≤ (B : ℝ) * T + 2 * (B * T * T) := by positivity
    linarith
  refine ⟨L, B, Ψ, Λ, κ, (Real.exp_pos _).le, hκ0, hL, hB, hFc,
    fun t ht z => ⟨hΨr t ht z, hΨl t ht z⟩, fun t ht z z' => ?_, fun t ht z => ?_,
    fun t ht z => ?_, fun t ht t' ht' y => ?_⟩
  · exact (hΨL t ht).dist_le_mul z z'
  · rw [← hf0, ← htr t ht (Ψ t z), hΨr t ht z]
  · have := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.disp_le hB hsol.flow_zero hode (Ψ t z) ht
    rw [hΨr t ht z] at this
    exact this.trans hκ1
  · -- speed bound along `[min t t', max t t']`
    wlog htt : t ≤ t' generalizing t t'
    · have := this t' ht' t ht (le_of_not_ge htt)
      rwa [norm_sub_rev, abs_sub_comm] at this
    have hsub : Icc t t' ⊆ Icc 0 T := Icc_subset_Icc ht.1 ht'.2
    have hbd : ∀ u ∈ Ico t t', ‖((Φ u y).2, F u (Φ u y).1)‖ ≤ ‖y.2‖ + κ := by
      intro u hu
      have hu' := hsub (Ico_subset_Icc_self hu)
      have hv := KineticRiesz.LaneA.charFlow_vel_norm hB hsol.flow_zero hode y hu'
      refine norm_prod_le_iff.2 ⟨hv.trans (by linarith), (hB u hu' _).trans ?_⟩
      linarith [norm_nonneg y.2]
    have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => Φ u y)
      (f' := fun u => ((Φ u y).2, F u (Φ u y).1))
      (fun u hu => (hode y u (hsub hu)).mono hsub) hbd t' ⟨htt, le_rfl⟩
    rw [norm_sub_rev, abs_of_nonpos (by linarith)]
    calc ‖Φ t' y - Φ t y‖ ≤ (‖y.2‖ + κ) * (t' - t) := key
      _ = -(t - t') * (‖y.2‖ + κ) := by ring

end KineticRiesz.Impl.LaneE.Criterion
