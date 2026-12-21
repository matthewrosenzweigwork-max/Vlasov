module

public import KineticRiesz.Impl.IntFlowInv
public import KineticRiesz.Frozen.Shared.velocitySlab
public import KineticRiesz.Frozen.Shared.pushDensity

/-!
# Density-gap lemma (item 2b, B3) — LANE B

Source l.9293-9305 ("For an unchanged initial density ... differ, after integrating in velocity,
by at most `C_{M,T} D(t)` in supremum norm for `D(t) ≤ 1`"), for the integral-form flows of
`KineticRiesz.Impl.IntFlow`, and the identification of the position marginal of `pushDensity`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.IntFlow

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Lipschitz seminorm of `g` on the velocity slab `D_ν` (the summand of eq:slabs). -/
@[expose] noncomputable def slabLip (g : Phase d → ℝ) (ν : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z'

/-- Supremum of `g` on the velocity slab `D_ν` (the summand of eq:slabs). -/
noncomputable def slabSup (g : Phase d → ℝ) (ν : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)

/-- The closed velocity box `{v : |ν_i - v_i| ≤ ρ ∀ i}`. -/
def velBox (ρ : ℝ) (ν : Fin d → ℤ) : Set (Pos d) :=
  {v | ∀ i, |(ν i : ℝ) - v.ofLp i| ≤ ρ}

theorem edist_le_slabLip {g : Phase d → ℝ} {ν : Fin d → ℤ} {z z' : Phase d}
    (hz : z ∈ velocitySlab ν) (hz' : z' ∈ velocitySlab ν) :
    edist (g z) (g z') ≤ slabLip g ν * edist z z' := by
  by_cases h : z = z'
  · subst h; simp
  have : edist (g z) (g z') / edist z z' ≤ slabLip g ν :=
    le_iSup₂_of_le z hz (le_iSup₂_of_le z' hz' (le_iSup_of_le h le_rfl))
  exact (ENNReal.div_le_iff (edist_pos.2 h).ne' (edist_ne_top z z')).1 this

theorem dist_le_slabLip {g : Phase d → ℝ} {ν : Fin d → ℤ} (hL : slabLip g ν ≠ ⊤) {z z' : Phase d}
    (hz : z ∈ velocitySlab ν) (hz' : z' ∈ velocitySlab ν) :
    dist (g z) (g z') ≤ (slabLip g ν).toReal * dist z z' := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hL (edist_ne_top _ _)) (edist_le_slabLip hz hz')
  rwa [ENNReal.toReal_mul, ← dist_edist, ← dist_edist] at this

theorem le_slabSup {g : Phase d → ℝ} {ν : Fin d → ℤ} (hS : slabSup g ν ≠ ⊤) {z : Phase d}
    (hz : z ∈ velocitySlab ν) : g z ≤ (slabSup g ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hS).1
    (le_iSup₂ (f := fun z (_ : z ∈ velocitySlab ν) => ENNReal.ofReal (g z)) z hz)

theorem abs_coord_le (w : Pos d) (i : Fin d) : |w.ofLp i| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w i
  rwa [Real.norm_eq_abs] at this

/-- The rounded slab of `z`. -/
noncomputable def roundIdx (z : Phase d) : Fin d → ℤ := fun i => round (z.2.ofLp i)

theorem mem_slab_of_near {z w : Phase d} (hw : ‖w - z‖ ≤ 1 / 2) :
    w ∈ velocitySlab (roundIdx z) := by
  intro i
  have h1 := abs_sub_round (z.2.ofLp i)
  have h2 : |w.2.ofLp i - z.2.ofLp i| ≤ ‖w - z‖ := by
    have := abs_coord_le (w.2 - z.2) i
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
    exact this.trans (by simpa using norm_snd_le (w - z))
  simp only [roundIdx]
  calc |w.2.ofLp i - (round (z.2.ofLp i) : ℝ)|
      = |(w.2.ofLp i - z.2.ofLp i) + (z.2.ofLp i - round (z.2.ofLp i))| := by ring_nf
    _ ≤ |w.2.ofLp i - z.2.ofLp i| + |z.2.ofLp i - round (z.2.ofLp i)| := abs_add_le _ _
    _ ≤ 1 := by linarith

theorem mem_slab_round (z : Phase d) : z ∈ velocitySlab (roundIdx z) :=
  mem_slab_of_near (by simp)

theorem continuous_of_slabLip {g : Phase d → ℝ} (hL : ∀ ν, slabLip g ν ≠ ⊤) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hLip : LipschitzOnWith (slabLip g (roundIdx z)).toNNReal g (velocitySlab (roundIdx z)) :=
    fun a ha b hb => by
      rw [ENNReal.coe_toNNReal (hL _)]; exact edist_le_slabLip ha hb
  refine hLip.continuousOn.continuousAt (Filter.mem_of_superset
    (Metric.closedBall_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)) fun w hw => ?_)
  exact mem_slab_of_near (by rw [Metric.mem_closedBall, dist_eq_norm] at hw; exact hw)

theorem nonneg_of_continuous {g f₀ : Phase d → ℝ} (hc : Continuous g) (hf₀ : ∀ z, 0 ≤ f₀ z)
    (hgf : g =ᵐ[volume] f₀) (z : Phase d) : 0 ≤ g z := by
  have hopen : IsOpen {z | g z < 0} := isOpen_lt hc continuous_const
  have hae : ∀ᵐ z ∂(volume : Measure (Phase d)), ¬ g z < 0 :=
    hgf.mono fun z hz => by rw [hz]; exact not_lt.2 (hf₀ z)
  rw [ae_iff] at hae
  simp only [not_not] at hae
  have hempty := hopen.eq_empty_of_measure_zero hae
  by_contra h
  have hz : z ∈ {z | g z < 0} := lt_of_not_ge h
  rw [hempty] at hz
  exact hz

theorem measurableSet_velBox (ρ : ℝ) (ν : Fin d → ℤ) : MeasurableSet (velBox ρ ν) := by
  have : IsClosed (velBox ρ ν) := by
    simp only [velBox, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  exact this.measurableSet

theorem velBox_subset (ρ : ℝ) (ν : Fin d → ℤ) :
    velBox ρ ν ⊆ Metric.closedBall (WithLp.toLp 2 (fun i => (ν i : ℝ)))
      (Real.sqrt (∑ _i : Fin d, ρ ^ 2)) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have := hv i
  rw [abs_sub_comm] at this
  have h : ‖(v - WithLp.toLp 2 (fun i => (ν i : ℝ))) i‖ ≤ ρ := by
    simpa [Real.norm_eq_abs] using this
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem volume_velBox_le (ρ : ℝ) (ν : Fin d → ℤ) :
    volume (velBox ρ ν) ≤ volume (Metric.closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, ρ ^ 2))) :=
  (measure_mono (velBox_subset ρ ν)).trans (Measure.addHaar_closedBall_center volume _ _).le

theorem lintegral_velBox_tsum (ρ : ℝ) (c : (Fin d → ℤ) → ℝ≥0∞) :
    ∫⁻ v, ∑' ν, (velBox ρ ν).indicator (fun _ => c ν) v ≤
      (∑' ν, c ν) * volume (Metric.closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, ρ ^ 2))) := by
  rw [lintegral_tsum fun ν => (measurable_const.indicator (measurableSet_velBox ρ ν)).aemeasurable,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun ν => ?_
  rw [lintegral_indicator_const (measurableSet_velBox ρ ν)]
  exact mul_le_mul_right (volume_velBox_le ρ ν) _

theorem abs_coord_sub_le (a b : Pos d) (i : Fin d) : |a.ofLp i - b.ofLp i| ≤ ‖a - b‖ := by
  have := abs_coord_le (a - b) i
  simpa only [WithLp.ofLp_sub, Pi.sub_apply] using this

theorem mem_velBox_round {z : Phase d} {v : Pos d} {ρ : ℝ} (h : ‖z.2 - v‖ + 1 / 2 ≤ ρ) :
    v ∈ velBox ρ (roundIdx z) := by
  intro i
  have h1 := abs_sub_round (z.2.ofLp i)
  rw [abs_sub_comm] at h1
  have h2 := abs_coord_sub_le z.2 v i
  simp only [roundIdx]
  calc |(round (z.2.ofLp i) : ℝ) - v.ofLp i|
      = |((round (z.2.ofLp i) : ℝ) - z.2.ofLp i) + (z.2.ofLp i - v.ofLp i)| := by ring_nf
    _ ≤ |(round (z.2.ofLp i) : ℝ) - z.2.ofLp i| + |z.2.ofLp i - v.ofLp i| := abs_add_le _ _
    _ ≤ ρ := by linarith

/-- Chaining the slab Lipschitz bounds along the segment `[Z, Z']` (source l.9296-9299: "the
velocity components on the segment between them belong to `B(v, M)`"). -/
theorem abs_sub_le_segment {g : Phase d → ℝ} (hL : ∀ ν, slabLip g ν ≠ ⊤)
    (hΛ : (∑' ν, slabLip g ν) ≠ ⊤) {Z Z' : Phase d} {v : Pos d} {R E : ℝ}
    (hE : ‖Z' - Z‖ ≤ E) (hZ : ‖Z.2 - v‖ ≤ R) :
    |g Z' - g Z| ≤
      ‖Z' - Z‖ * (∑' ν, (velBox (R + E + 1) ν).indicator (fun _ => slabLip g ν) v).toReal := by
  have hGt : (∑' ν, (velBox (R + E + 1) ν).indicator (fun _ => slabLip g ν) v) ≠ ⊤ :=
    ne_top_of_le_ne_top hΛ (ENNReal.tsum_le_tsum fun ν =>
      Set.indicator_le_self' (fun _ _ => zero_le) v)
  obtain ⟨G, hG⟩ : ∃ G, G = (∑' ν, (velBox (R + E + 1) ν).indicator (fun _ => slabLip g ν) v).toReal :=
    ⟨_, rfl⟩
  rw [← hG]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈2 * E⌉₊ + 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have h2E : 2 * ‖Z' - Z‖ ≤ N := by
    have := Nat.le_ceil (2 * E)
    rw [hN]; push_cast; linarith
  have hsmall : ‖Z' - Z‖ / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  let w : ℕ → Phase d := fun k => Z + ((k : ℝ) / N) • (Z' - Z)
  have hw0 : w 0 = Z := by simp [w]
  have hwN : w N = Z' := by simp [w, div_self hNpos.ne']
  have hstep : ∀ k, ‖w (k + 1) - w k‖ = ‖Z' - Z‖ / N := fun k => by
    have : w (k + 1) - w k = (1 / (N : ℝ)) • (Z' - Z) := by
      show Z + _ - (Z + _) = _
      rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hwk : ∀ k ≤ N, ‖w k - Z‖ ≤ ‖Z' - Z‖ := fun k hk => by
    have : w k - Z = ((k : ℝ) / N) • (Z' - Z) := by simp [w]
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (k : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hk
    nlinarith [norm_nonneg (Z' - Z)]
  have hterm : ∀ k < N, |g (w (k + 1)) - g (w k)| ≤ G * (‖Z' - Z‖ / N) := fun k hk => by
    have hk1 : w k ∈ velocitySlab (roundIdx (w k)) := mem_slab_round _
    have hk2 : w (k + 1) ∈ velocitySlab (roundIdx (w k)) :=
      mem_slab_of_near (by rw [hstep]; exact hsmall)
    have hd := dist_le_slabLip (hL _) hk2 hk1
    rw [Real.dist_eq, dist_eq_norm, hstep] at hd
    have hv : v ∈ velBox (R + E + 1) (roundIdx (w k)) := by
      refine mem_velBox_round ?_
      have h1 : ‖(w k).2 - Z.2‖ ≤ ‖w k - Z‖ := by simpa using norm_snd_le (w k - Z)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (w k).2 Z.2 v
      have h3 := hwk k hk.le
      linarith
    have hLG : (slabLip g (roundIdx (w k))).toReal ≤ G := by
      rw [hG]
      refine ENNReal.toReal_mono hGt ?_
      calc slabLip g (roundIdx (w k))
          = (velBox (R + E + 1) (roundIdx (w k))).indicator
              (fun _ => slabLip g (roundIdx (w k))) v := (indicator_of_mem hv (fun _ => slabLip g (roundIdx (w k)))).symm
        _ ≤ _ := ENNReal.le_tsum
            (f := fun ν => (velBox (R + E + 1) ν).indicator (fun _ => slabLip g ν) v) _
    exact hd.trans (mul_le_mul_of_nonneg_right hLG (by positivity))
  calc |g Z' - g Z| = |∑ k ∈ Finset.range N, (g (w (k + 1)) - g (w k))| := by
        rw [Finset.sum_range_sub (fun k => g (w k)), hwN, hw0]
    _ ≤ ∑ k ∈ Finset.range N, |g (w (k + 1)) - g (w k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, G * (‖Z' - Z‖ / N) :=
        Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.1 hk)
    _ = ‖Z' - Z‖ * G := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-! ### Flow-level statements -/

section Flow

variable {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}

/-- A right inverse of the time-`t` flow map is continuous (backward Gronwall). -/
theorem inv_continuous
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) : Continuous Ψ := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨Real.exp ((max 1 L : ℝ≥0) * t), (Real.exp_pos _).le⟩) fun y y' => ?_).continuous
  have := dist_le_rev hint heq hLip hB (Ψ y) (Ψ y') ht
  rw [hΨ y, hΨ y'] at this
  rw [mul_comm]; exact this

/-- Velocity displacement of a right inverse of the time-`t` flow map. -/
theorem inv_vel
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) (y : Phase d) : ‖(Ψ y).2 - y.2‖ ≤ B * T := by
  have h := vel_sub hint heq hB (Ψ y) le_rfl ht.1 ht.2
  rw [hΨ y, flow_zero hint heq _ (ht.1.trans ht.2), sub_zero] at h
  rw [norm_sub_rev]
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 B.2)

/-- Velocity slices of `g ∘ Ψ` are integrable. -/
theorem integrable_slice {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hS : (∑' ν, slabSup g ν) ≠ ⊤) (hL : ∀ ν, slabLip g ν ≠ ⊤)
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) (x : Pos d) :
    Integrable (fun v => g (Ψ (x, v))) := by
  have hc := continuous_of_slabLip hL
  have hΨc := inv_continuous hLip hB hint heq ht hΨ
  have hm : Continuous (fun v : Pos d => g (Ψ (x, v))) :=
    hc.comp (hΨc.comp (continuous_const.prodMk continuous_id))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hp : ∀ v, ‖g (Ψ (x, v))‖ₑ ≤
      ∑' ν, (velBox (B * T + 1) ν).indicator (fun _ => slabSup g ν) v := fun v => by
    have hz := mem_slab_round (Ψ (x, v))
    have hv : v ∈ velBox (B * T + 1) (roundIdx (Ψ (x, v))) := by
      refine mem_velBox_round ?_
      have := inv_vel hB hint heq ht hΨ (x, v)
      simp only at this
      linarith
    rw [Real.enorm_eq_ofReal (nonneg_of_continuous hc hf₀ hgf _)]
    calc ENNReal.ofReal (g (Ψ (x, v))) ≤ slabSup g (roundIdx (Ψ (x, v))) :=
          le_iSup₂ (f := fun z (_ : z ∈ velocitySlab (roundIdx (Ψ (x, v)))) =>
            ENNReal.ofReal (g z)) _ hz
      _ = (velBox (B * T + 1) (roundIdx (Ψ (x, v)))).indicator
            (fun _ => slabSup g (roundIdx (Ψ (x, v)))) v :=
          (indicator_of_mem hv (fun _ => slabSup g (roundIdx (Ψ (x, v))))).symm
      _ ≤ _ := ENNReal.le_tsum
            (f := fun ν => (velBox (B * T + 1) ν).indicator (fun _ => slabSup g ν) v) _
  exact (lintegral_mono hp).trans_lt ((lintegral_velBox_tsum _ _).trans_lt
    (ENNReal.mul_lt_top hS.lt_top measure_closedBall_lt_top))

end Flow

/-- (B3) Density-gap lemma (source l.9293-9305). Let `g` satisfy the two slab conditions of
eq:slabs (the `d - 2 < s` clause of `IsRotationAdmissible`) and agree a.e. with a nonnegative `f₀`.
For `T`, `L`, `B` there is a constant `C` such that, for any two integral-form characteristic
flows `Φ, Φ'` (fields `F, F'`, `L`-Lipschitz and `B`-bounded on `[0,T]`), any `t ∈ [0,T]`,
any right inverses `Ψ, Ψ'` of `Φ t, Φ' t`, and any `D ≤ 1` with `‖Φ t z - Φ' t z‖ ≤ D` for all
`z`, the velocity integrals `ρ_t x = ∫ g (Ψ (x, v)) dv` satisfy `|ρ_t x - ρ'_t x| ≤ C D`
for every `x`. -/
theorem density_gap {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ, ∀ (F F' : ℝ → Pos d → Pos d) (Φ Φ' : ℝ → Phase d → Phase d),
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F' t)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F' t x‖ ≤ B) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun u => ((Φ' u z).2, F' u (Φ' u z).1)) volume 0 t) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        Φ' t z = z + ∫ u in (0 : ℝ)..t, ((Φ' u z).2, F' u (Φ' u z).1)) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ Ψ Ψ' : Phase d → Phase d,
        Function.RightInverse Ψ (Φ t) → Function.RightInverse Ψ' (Φ' t) →
        ∀ D : ℝ, D ≤ 1 → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) →
        ∀ x : Pos d, |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ' (x, v))| ≤ C * D := by
  have hΛ : (∑' ν, slabLip g ν) ≠ ⊤ := hlipg.ne
  have hS : (∑' ν, slabSup g ν) ≠ ⊤ := hsup.ne
  have hL : ∀ ν, slabLip g ν ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hΛ
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((max 1 L : ℝ≥0) * T) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume (Metric.closedBall (0 : Pos d)
      (Real.sqrt (∑ _i : Fin d, (B * T + E + 1) ^ 2))) := ⟨_, rfl⟩
  refine ⟨E * ((∑' ν, slabLip g ν).toReal * V.toReal), ?_⟩
  intro F F' Φ Φ' hLip hB hint heq hLip' hB' hint' heq' t ht Ψ Ψ' hΨ hΨ' D hD1 hD x
  have ha := integrable_slice hf₀ hgf hS hL hLip hB hint heq ht hΨ x
  have hb := integrable_slice hf₀ hgf hS hL hLip' hB' hint' heq' ht hΨ' x
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hEt : Real.exp ((max 1 L : ℝ≥0) * t) ≤ E := by
    rw [hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))
  have hp : ∀ v, ENNReal.ofReal ‖g (Ψ (x, v)) - g (Ψ' (x, v))‖ ≤ ENNReal.ofReal (E * D) *
      ∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v := fun v => by
    have hZZ : ‖Ψ' (x, v) - Ψ (x, v)‖ ≤ E * D := by
      have h := dist_le_rev hint heq hLip hB (Ψ (x, v)) (Ψ' (x, v)) ht
      have h2 : dist (Φ t (Ψ (x, v))) (Φ t (Ψ' (x, v))) ≤ D := by
        calc dist (Φ t (Ψ (x, v))) (Φ t (Ψ' (x, v)))
            = dist (Φ' t (Ψ' (x, v))) (Φ t (Ψ' (x, v))) := by rw [hΨ (x, v), hΨ' (x, v)]
          _ = ‖Φ t (Ψ' (x, v)) - Φ' t (Ψ' (x, v))‖ := by rw [dist_comm, dist_eq_norm]
          _ ≤ D := hD _
      rw [norm_sub_rev, ← dist_eq_norm]
      calc dist (Ψ (x, v)) (Ψ' (x, v)) ≤ D * Real.exp ((max 1 L : ℝ≥0) * t) :=
            h.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
        _ ≤ D * E := mul_le_mul_of_nonneg_left hEt hD0
        _ = E * D := mul_comm _ _
    have hZv : ‖(Ψ (x, v)).2 - v‖ ≤ B * T := inv_vel hB hint heq ht hΨ (x, v)
    have hseg := abs_sub_le_segment hL hΛ (E := E) (R := B * T)
      (hZZ.trans (by nlinarith)) hZv
    have hGt : (∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v) ≠ ⊤ :=
      ne_top_of_le_ne_top hΛ (ENNReal.tsum_le_tsum fun ν =>
        Set.indicator_le_self' (fun _ _ => zero_le) v)
    rw [Real.norm_eq_abs, abs_sub_comm]
    calc ENNReal.ofReal |g (Ψ' (x, v)) - g (Ψ (x, v))|
        ≤ ENNReal.ofReal ((E * D) *
            (∑' ν, (velBox (B * T + E + 1) ν).indicator (fun _ => slabLip g ν) v).toReal) :=
          ENNReal.ofReal_le_ofReal (hseg.trans
            (mul_le_mul_of_nonneg_right hZZ ENNReal.toReal_nonneg))
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGt]
  have hVt : V ≠ ⊤ := by rw [hV]; exact measure_closedBall_lt_top.ne
  calc |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ' (x, v))|
      = ‖∫ v, (g (Ψ (x, v)) - g (Ψ' (x, v)))‖ := by rw [integral_sub ha hb, Real.norm_eq_abs]
    _ ≤ (∫⁻ v, ENNReal.ofReal ‖g (Ψ (x, v)) - g (Ψ' (x, v))‖).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (E * D) * ((∑' ν, slabLip g ν) * V)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top hΛ hVt)) ?_
        refine (lintegral_mono hp).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hV]
        exact mul_le_mul_right (lintegral_velBox_tsum _ _) _
    _ = E * ((∑' ν, slabLip g ν).toReal * V.toReal) * D := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring

/-- Identification of the position marginal of `pushDensity`: for `t ∈ [0,T]` and any right
inverse `Ψ` of `Φ t`, `(pushDensity f₀ Φ t).map Prod.fst` has density `x ↦ ∫ g (Ψ (x, v)) dv`. -/
theorem pushDensity_map_fst {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) :
    (pushDensity f₀ Φ t).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal (∫ v, g (Ψ (x, v)))) := by
  have hS : (∑' ν, slabSup g ν) ≠ ⊤ := hsup.ne
  have hL : ∀ ν, slabLip g ν ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hlipg.ne
  obtain ⟨hc, hinj, hmp⟩ := intFlow_measurePreserving hLip hB hmeas hint heq t ht
  have hgc := continuous_of_slabLip hL
  have hΨc := inv_continuous hLip hB hint heq ht hΨ
  have hleft : ∀ z, Ψ (Φ t z) = z := fun z => hinj (hΨ (Φ t z))
  obtain ⟨k, hk⟩ : ∃ k : Phase d → ℝ≥0∞, k = fun y => ENNReal.ofReal (g (Ψ y)) := ⟨_, rfl⟩
  have hkm : Measurable k := by
    rw [hk]; exact ENNReal.measurable_ofReal.comp (hgc.comp hΨc).measurable
  have step1 : pushDensity f₀ Φ t = volume.withDensity k := by
    ext s hs
    rw [pushDensity, Measure.map_apply hc.measurable hs, withDensity_apply _ (hc.measurable hs),
      withDensity_apply _ hs]
    have e1 : ∫⁻ z in Φ t ⁻¹' s, ENNReal.ofReal (f₀ z) =
        ∫⁻ z in Φ t ⁻¹' s, ENNReal.ofReal (g z) :=
      lintegral_congr_ae (ae_restrict_of_ae (hgf.mono fun z hz => by simp only [hz]))
    rw [e1, ← lintegral_indicator (hc.measurable hs), ← lintegral_indicator hs,
      ← hmp.lintegral_comp (hkm.indicator hs)]
    refine lintegral_congr fun z => ?_
    by_cases hz : Φ t z ∈ s
    · rw [indicator_of_mem (show z ∈ Φ t ⁻¹' s from hz), indicator_of_mem hz, hk]
      simp only [hleft]
    · rw [indicator_of_notMem (show z ∉ Φ t ⁻¹' s from hz), indicator_of_notMem hz]
  have step2 : (volume.withDensity k).map Prod.fst =
      (volume : Measure (Pos d)).withDensity (fun x => ∫⁻ v, k (x, v)) := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs),
      ← lintegral_indicator hs, Measure.volume_eq_prod (Pos d) (Pos d),
      lintegral_prod _ (hkm.indicator (measurable_fst hs)).aemeasurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact lintegral_congr fun v => indicator_of_mem (show (x, v) ∈ Prod.fst ⁻¹' s from hx) _
    · rw [indicator_of_notMem hx]
      rw [← lintegral_zero]
      exact lintegral_congr fun v =>
        indicator_of_notMem (show (x, v) ∉ Prod.fst ⁻¹' s from hx) _
  rw [step1, step2]
  congr 1
  funext x
  rw [hk]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_slice hf₀ hgf hS hL hLip hB hint heq ht hΨ x)
    (Filter.Eventually.of_forall fun v => nonneg_of_continuous hgc hf₀ hgf _)).symm

end KineticRiesz.Impl.IntFlow
