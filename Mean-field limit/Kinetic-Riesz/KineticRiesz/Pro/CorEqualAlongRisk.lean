module
public import KineticRiesz.Pro.ThMainAssembly
public import KineticRiesz.Pro.CorEqualPrepared
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}


theorem first_label_along {u : ℕ → Phase d → ℝ} (hu : ∀ j, IsProbDensity (u j))
    {P : (j : ℕ) → Measure (Config d (I j))}
    (h1 : ∀ j (hj : 1 ≤ I j), margLE 1 hj (P j) = prodLaw (u j) 1)
    (j : ℕ) (hj : 1 ≤ I j) :
    ∃ i : Fin (I j), (P j).map (fun Z => Z i) = densMeas (u j) := by
  have := restore_densMeas_isProb (hu j)
  refine ⟨Fin.castLE hj 0, ?_⟩
  let π := fun Z : Config d (I j) => fun i : Fin 1 => Z (Fin.castLE hj i)
  have hm : Measurable π := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have h := h1 j hj
  change (P j).map π = _ at h
  change (P j).map ((fun X : Config d 1 => X 0) ∘ π) = _
  rw [← Measure.map_map (measurable_pi_apply _) hm,h]
  exact (measurePreserving_eval (fun _ : Fin 1 => densMeas (u j)) 0).map_eq

theorem kl_along_limit {u : Phase d → ℝ} {Q : (n : ℕ) → Measure (Config d (I n))}
    (h : InitAlong I u Q) (hk : 1 ≤ k) :
    Tendsto (fun n => KLerr u (Q n) k) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  exact (h.2 k hk ε hε).mono fun _ h => iSup_le h

theorem risk_transfer_along (hI : Tendsto I atTop atTop) (hs : 0 ≤ s) (hT : 0 < T) {f : Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f T Φ)
    {u : ℕ → Phase d → ℝ} (hu : ∀ j, IsProbDensity (u j))
    {Φj : ℕ → ℝ → Phase d → Phase d}
    (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc (0 : ℝ) T ×ˢ univ))
    (hsj : ∀ᶠ j in atTop, IsRieszCharSol s (u j) T (Φj j))
    (hweak : ∀ φ : BoundedContinuousFunction (Trace d T) ℝ,
      Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (u j))) atTop
        (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f))))
    {P : (j : ℕ) → Measure (Config d (I j))} [∀ j, IsProbabilityMeasure (P j)]
    (hsym : ∀ j, IsSymmetric (P j))
    (h1 : ∀ n (hn : 1 ≤ I n), margLE 1 hn (P n) = prodLaw (u n) 1)
    (hr : Tendsto (fun j => risk s (charPathOf (hcj j)) (P j)) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (ha1 : ∀ j, a j < 1) (hat : Tendsto a atTop (𝓝 1))
    (R : (j : ℕ) → Measure (Config d (I j))) [∀ j, IsProbabilityMeasure (R j)] :
    Tendsto (fun j => risk s (charPathOf hΦ.flow_continuous) (blend (a j) (P j) (R j)))
      atTop (𝓝 0) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let γ := charPathOf hΦ.flow_continuous
  have hγ : Continuous γ := KineticRiesz.Impl.LaneE.X5c.continuous_charPathOf hΦ.flow_continuous
  let D := fun p : Trace d T => min 1 (dist p (γ (p t₀)))
  have hD : Continuous D :=
    continuous_const.min (continuous_id.dist (hγ.comp (continuous_eval_const t₀)))
  let φ : BoundedContinuousFunction (Trace d T) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨D, hD⟩ 1 (by
      intro x y
      change dist (D x) (D y) ≤ 1
      have hle : ∀ p, D p ≤ 1 := fun _ => min_le_left _ _
      have hnn : ∀ p, 0 ≤ D p := fun _ => le_min zero_le_one dist_nonneg
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hle x, hle y, hnn x, hnn y])
  have hz : ∀ z, φ (γ z) = 0 := by
    intro z
    have h0 : γ z t₀ = z := by
      change Φ 0 z = z
      rw [hΦ.flow_eq z 0 t₀.property, intervalIntegral.integral_same, add_zero]
    change min 1 (dist (γ z) (γ (γ z t₀))) = 0
    simp [h0]
  have hconv := hweak φ
  change Tendsto _ _ (𝓝 (∫ z, φ (γ z) ∂densMeas f)) at hconv
  simp only [hz, integral_zero] at hconv
  have hupp := (hr.add hconv).add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hat)
  simp only [sub_self, add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun _ => risk_nn _ _ _) ?_
  filter_upwards [hsj, hI.eventually (eventually_ge_atTop 1)] with j hj hj1
  obtain ⟨i, hi⟩ := first_label_along hu h1 j hj1
  have he : ∀ z, φ (charPathOf (hcj j) z) =
      min 1 (dist (charPathOf (hcj j) z) (γ z)) := by
    intro z
    have h0 : charPathOf (hcj j) z t₀ = z := by
      change Φj j 0 z = z
      rw [hj.flow_eq z 0 t₀.property, intervalIntegral.integral_same, add_zero]
    change min 1 (dist (charPathOf (hcj j) z) (γ (charPathOf (hcj j) z t₀))) = _
    rw [h0]
  simp only [he]
  exact (risk_blend_le (ha j) (ha1 j) hs hγ.measurable).trans
    (add_le_add_left (risk_change hs hγ.measurable (char_meas (hcj j)) (hsym j) i hi) _)

theorem track_transfer_along (hI : Tendsto I atTop atTop) {w : ℕ → Phase d → ℝ} (hw : ∀ j, IsProbDensity (w j))
    (hwm : ∀ j, Measurable (w j))
    {P : (n : ℕ) → Measure (Config d (I n))} [∀ n, IsProbabilityMeasure (P n)]
    (hsym : ∀ n, IsSymmetric (P n))
    (h1 : ∀ n (hn : 1 ≤ I n), margLE 1 hn (P n) = prodLaw (w n) 1)
    {φ : ℕ → ℝ → Phase d → Phase d}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ z,
            w j z ≠ 0 → ‖Φ t z - φ j t z‖ ≤ ε)
    (ht : Tendsto (fun n => track s T (φ n) (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => track s T Φ (P n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' := ENNReal.half_pos hε.ne'
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  rw [mul_zero] at ht'
  have hδ : Tendsto (fun δ : ℝ => ENNReal.ofReal (4 * δ^2)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun δ : ℝ => 4 * δ^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).pow 2).const_mul (4:ℝ)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  obtain ⟨δ,hδ0,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (hδ.eventually_lt_const hε')).exists

  filter_upwards [hI.eventually (eventually_gt_atTop 0), ht'.eventually_lt_const hε', he δ hδ0] with n hn hℓ hh
  obtain ⟨i,hi⟩ := first_label_along hw h1 n hn
  exact (track_change hn (hsym n) i hi (hwm n) hh).trans
    ((add_le_add hℓ.le hδ'.le).trans_eq (ENNReal.add_halves _))

theorem track_blend_along {P R : (n : ℕ) → Measure (Config d (I n))} {a : ℕ → ℝ}
    (ha : ∀ n, a n < 1) (ht : Tendsto (fun n => track s T Φ (P n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => ENNReal.ofReal (1 - a n) * track s T Φ (R n)) atTop (𝓝 0)) :
    Tracking I (fun _ => odeField s 1) T
      (fun n => blend (a n) (P n) (R n)) (fun t => Φ t) := by
  have hh := ht.add hr
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    fun n => ?_
  simp only [blend, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact add_le_add_left (mul_le_of_le_one_left zero_le (by simpa using (ha n).le)) _

theorem risk_of_tracking_prob_along {γ : Phase d → Trace d T} (hI : Tendsto I atTop atTop) (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d (I n))) [∀ n, IsProbabilityMeasure (Q n)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ (I n : ℝ≥0∞)⁻¹ * ∑ i,
          ⨆ t : Icc (0 : ℝ) T, edist (particlePath (odeField s 1) T Z t i) (γ (Z i) t)})
          atTop (𝓝 0)) :
    Tendsto (fun n => risk s γ (Q n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' := half_pos hε
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (h _ (ENNReal.ofReal_pos.2 hε'))
  rw [ENNReal.toReal_zero] at ht
  filter_upwards [ht.eventually_lt_const hε', hI.eventually (eventually_gt_atTop 0)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (risk_nn _ _ _)]
  refine (risk_le_tail (P := Q n) hs hγ _ hε' hn').trans_lt ?_
  simp_rw [ContinuousMap.edist_eq_iSup]
  exact (add_lt_add_right hn (ε/2)).trans_eq (add_halves ε)

end KineticRiesz.Pro.EqualGrid
