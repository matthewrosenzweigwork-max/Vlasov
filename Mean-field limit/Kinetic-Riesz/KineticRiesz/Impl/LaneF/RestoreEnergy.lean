module

public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# lem:restore, nodes R6-R8: the energy clauses (l.4976-4999), generic potential `W`

For a probability `r` with `γ r ≤ f` (R1) the source bounds
`γ E_{r^{⊗N}} |H_N - H(f)| ≤ γ|H(f)| + γ∫|v|² r + γ∬ W₊ r⊗r + γ∬ W₋ r⊗r` and lets `γ → 0`:
* kinetic and `W₋` terms: `γ ∫ |G| r ≤ Lγ + ∫_{|G|>L} |G| f` (l.4994-4996), node R7;
* `W₊` term: split at a radius `R` (l.4978-4991): near part `≤ ‖ρ_f‖_∞ ∫_{B_R} W₊`, far part
  `≤ γ sup_{|u|≥R} W`, node R6. Instead of the explicit rates of eq:residual we choose `R` by
  absolute continuity of `∫_{B_R} W₊` (proof route deviation; same statement).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- `γ K ≤ η` for small `γ`. -/
theorem restore_small_const {K : ℝ≥0∞} (hK : K ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ENNReal.ofReal γ * K ≤ η := by
  have h : Tendsto (fun γ : ℝ => ENNReal.ofReal γ * K) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (Or.inr hK)
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (h (Iio_mem_nhds hη))
  refine ⟨δ, hδ, fun γ hγ0 hγ => le_of_lt (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ0]
  exact hγ

/-- R7 (l.4994-4996): `γ ∫ G dr → 0` uniformly over `r` with `r(univ) ≤ 1`, `γ r ≤ μ`. -/
theorem restore_ui {α : Type*} [MeasurableSpace α] (μ : Measure α) {G : α → ℝ≥0∞}
    (hGm : Measurable G) (hG : ∫⁻ x, G x ∂μ ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ r : Measure α, r univ ≤ 1 →
      ENNReal.ofReal γ • r ≤ μ → ENNReal.ofReal γ * ∫⁻ x, G x ∂r ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hS⟩ := exists_pos_setLIntegral_lt_of_measure_lt hG hη2.ne'
  -- a level `L` with `μ {L ≤ G} < δ`
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hG hδ.ne')
  set L : ℝ≥0∞ := (n : ℝ≥0∞) + 1 with hLdef
  have hL0 : L ≠ 0 := by simp [hLdef]
  have hLt : L ≠ ⊤ := by simp [hLdef]
  have hmeasL : μ {x | L ≤ G x} < δ := by
    refine (meas_ge_le_lintegral_div hGm.aemeasurable hL0 hLt).trans_lt ?_
    rw [ENNReal.div_lt_iff (Or.inl hL0) (Or.inl hLt)]
    rw [ENNReal.div_lt_iff (Or.inl hδ.ne') (Or.inr hG)] at hn
    calc ∫⁻ x, G x ∂μ < n * δ := hn
      _ ≤ L * δ := by gcongr; simp [hLdef]
      _ = δ * L := mul_comm _ _
  have htail := hS _ hmeasL
  obtain ⟨γ₀, hγ₀, hsmall⟩ := restore_small_const hLt hη2
  refine ⟨γ₀, hγ₀, fun γ hγ0 hγ r hr hle => ?_⟩
  have hSm : MeasurableSet {x | L ≤ G x} := measurableSet_le measurable_const hGm
  have hpt : ∀ x, G x ≤ L + {x | L ≤ G x}.indicator G x := by
    intro x
    by_cases hx : L ≤ G x
    · rw [indicator_of_mem (show x ∈ {x | L ≤ G x} from hx)]; exact le_add_self
    · rw [indicator_of_notMem (show x ∉ {x | L ≤ G x} from hx)]; simp at hx; simpa using hx.le
  calc ENNReal.ofReal γ * ∫⁻ x, G x ∂r = ∫⁻ x, G x ∂(ENNReal.ofReal γ • r) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ x, (L + {x | L ≤ G x}.indicator G x) ∂(ENNReal.ofReal γ • r) := lintegral_mono hpt
    _ = L * (ENNReal.ofReal γ * r univ) +
          ∫⁻ x, {x | L ≤ G x}.indicator G x ∂(ENNReal.ofReal γ • r) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal γ * L + ∫⁻ x, {x | L ≤ G x}.indicator G x ∂μ := by
        refine add_le_add ?_ (lintegral_mono' hle le_rfl)
        calc L * (ENNReal.ofReal γ * r univ) ≤ L * (ENNReal.ofReal γ * 1) := by gcongr
          _ = ENNReal.ofReal γ * L := by ring
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add (hsmall γ hγ0 hγ) ?_
        rw [lintegral_indicator hSm]; exact htail.le
    _ = η := ENNReal.add_halves η

theorem restore_densMeas_aemeasurable {f : Phase d → ℝ} (hf : IsProbDensity f) :
    AEMeasurable (fun z => ENNReal.ofReal (f z)) (volume : Measure (Phase d)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable

/-- `∫ F(z.1) f(z) dz = ∫ F ρ_f` (Fubini, l.4978). -/
theorem restore_lintegral_fst {f : Phase d → ℝ} (hf : IsProbDensity f) {F : Pos d → ℝ≥0∞}
    (hFm : Measurable F) (hF : ∀ x, F x ≠ ⊤) :
    ∫⁻ z, F z.1 ∂(densMeas f) = ∫⁻ x, F x * spatialDensityL f x := by
  unfold densMeas
  rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun z : Phase d => F z.1)
    (restore_densMeas_aemeasurable hf) (hFm.comp measurable_fst).aemeasurable]
  have hm : AEMeasurable (fun z : Phase d => ENNReal.ofReal (f z) * F z.1)
      ((volume : Measure (Pos d)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (restore_densMeas_aemeasurable hf).mul (hFm.comp measurable_fst).aemeasurable
  simp only [Pi.mul_apply]
  rw [Measure.volume_eq_prod, lintegral_prod _ hm]
  refine lintegral_congr fun x => ?_
  rw [spatialDensityL, ← lintegral_const_mul' _ _ (hF x)]
  exact lintegral_congr fun v => mul_comm _ _

/-- The spatial density is bounded: `∫ F ρ_f ≤ Mρ ∫ F`. -/
theorem restore_lintegral_rho_le {f : Phase d → ℝ} {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ) (F : Pos d → ℝ≥0∞) :
    ∫⁻ x, F x * spatialDensityL f x ≤ Mρ * ∫⁻ x, F x := by
  calc ∫⁻ x, F x * spatialDensityL f x ≤ ∫⁻ x, Mρ * F x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ] with x hx
        rw [mul_comm]; gcongr
    _ = Mρ * ∫⁻ x, F x := lintegral_const_mul' _ _ hMρ

/-- R6 near/far split at radius `R` for a fixed `x` (l.4978-4983). -/
theorem restore_near_far {f : Phase d → ℝ} (hf : IsProbDensity f) {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ) {W : Pos d → ℝ} (hWm : Measurable W)
    {R C : ℝ} (hfar : ∀ u : Pos d, R ≤ ‖u‖ → W u ≤ C) {γ : ℝ}
    (r : Measure (Phase d)) [IsProbabilityMeasure r] (hle : ENNReal.ofReal γ • r ≤ densMeas f)
    (x : Pos d) :
    ENNReal.ofReal γ * ∫⁻ w, ENNReal.ofReal (W (x - w.1)) ∂r ≤
      Mρ * (∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u)) +
        ENNReal.ofReal γ * ENNReal.ofReal C := by
  set g : Pos d → ℝ≥0∞ := (ball (0 : Pos d) R).indicator (fun u => ENNReal.ofReal (W u)) with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp hWm).indicator measurableSet_ball
  have hpt : ∀ w : Phase d, ENNReal.ofReal (W (x - w.1)) ≤ g (x - w.1) + ENNReal.ofReal C := by
    intro w
    by_cases hw : x - w.1 ∈ ball (0 : Pos d) R
    · rw [hg, indicator_of_mem hw]; exact le_self_add
    · rw [hg, indicator_of_notMem hw, zero_add]
      refine ENNReal.ofReal_le_ofReal (hfar _ ?_)
      simpa [mem_ball, dist_zero_right, not_lt] using hw
  have hFm : Measurable fun y : Pos d => g (x - y) := hgm.comp (measurable_const.sub measurable_id)
  have hFt : ∀ y, g (x - y) ≠ ⊤ := by
    intro y
    by_cases h : x - y ∈ ball (0 : Pos d) R
    · rw [hg, indicator_of_mem h]; exact ENNReal.ofReal_ne_top
    · rw [hg, indicator_of_notMem h]; exact ENNReal.zero_ne_top
  calc ENNReal.ofReal γ * ∫⁻ w, ENNReal.ofReal (W (x - w.1)) ∂r
      ≤ ENNReal.ofReal γ * ∫⁻ w, (g (x - w.1) + ENNReal.ofReal C) ∂r := by
        gcongr with w
        exact hpt w
    _ = ∫⁻ w, g (x - w.1) ∂(ENNReal.ofReal γ • r) + ENNReal.ofReal γ * ENNReal.ofReal C := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, mul_add,
          lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ w, g (x - w.1) ∂(densMeas f) + ENNReal.ofReal γ * ENNReal.ofReal C := by
        gcongr
    _ = (∫⁻ y, g (x - y) * spatialDensityL f y) + ENNReal.ofReal γ * ENNReal.ofReal C := by
        rw [restore_lintegral_fst hf hFm hFt]
    _ ≤ Mρ * (∫⁻ y, g (x - y)) + ENNReal.ofReal γ * ENNReal.ofReal C := by
        gcongr; exact restore_lintegral_rho_le hMρ hρ _
    _ = Mρ * (∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u)) +
          ENNReal.ofReal γ * ENNReal.ofReal C := by
        rw [lintegral_sub_left_eq_self, hg, lintegral_indicator measurableSet_ball]

theorem restore_measurable_pairW {W : Pos d → ℝ} (hWm : Measurable W) :
    Measurable fun p : Phase d × Phase d => ENNReal.ofReal (W (p.1.1 - p.2.1)) :=
  ENNReal.measurable_ofReal.comp
    (hWm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem restore_measurable_pairW_neg {W : Pos d → ℝ} (hWm : Measurable W) :
    Measurable fun p : Phase d × Phase d => ENNReal.ofReal (-W (p.1.1 - p.2.1)) :=
  ENNReal.measurable_ofReal.comp
    (hWm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).neg

/-- R6: `γ ∬ W₊(x-y) r r ≤ ‖ρ_f‖_∞ ∫_{B_R} W₊ + γ sup_{|u|≥R} W` (l.4978-4991). -/
theorem restore_pair_pos {f : Phase d → ℝ} (hf : IsProbDensity f) {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ) {W : Pos d → ℝ} (hWm : Measurable W)
    {R C : ℝ} (hfar : ∀ u : Pos d, R ≤ ‖u‖ → W u ≤ C) {γ : ℝ}
    (r : Measure (Phase d)) [IsProbabilityMeasure r] (hle : ENNReal.ofReal γ • r ≤ densMeas f) :
    ENNReal.ofReal γ * ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (W (p.1.1 - p.2.1)) ∂(r.prod r) ≤
      Mρ * (∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u)) +
        ENNReal.ofReal γ * ENNReal.ofReal C := by
  have hm := restore_measurable_pairW hWm
  rw [lintegral_prod _ hm.aemeasurable]
  calc ENNReal.ofReal γ * ∫⁻ z, ∫⁻ w, ENNReal.ofReal (W (z.1 - w.1)) ∂r ∂r
      = ∫⁻ z, ENNReal.ofReal γ * ∫⁻ w, ENNReal.ofReal (W (z.1 - w.1)) ∂r ∂r :=
        (lintegral_const_mul _ hm.lintegral_prod_right').symm
    _ ≤ ∫⁻ _z, (Mρ * (∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u)) +
          ENNReal.ofReal γ * ENNReal.ofReal C) ∂r :=
        lintegral_mono fun z => restore_near_far hf hMρ hρ hWm hfar r hle z.1
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The `W₋` pair term is controlled by one-particle moments (l.4997). -/
theorem restore_pair_neg (r : Measure (Phase d)) [IsProbabilityMeasure r] {G : Phase d → ℝ≥0∞}
    (hGm : Measurable G) {W : Pos d → ℝ}
    (hG : ∀ z w : Phase d, ENNReal.ofReal (-W (z.1 - w.1)) ≤ G z + G w) :
    ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r) ≤
      ∫⁻ z, 2 * G z ∂r := by
  calc ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r)
      ≤ ∫⁻ p : Phase d × Phase d, (G p.1 + G p.2) ∂(r.prod r) := lintegral_mono fun p => hG p.1 p.2
    _ = ∫⁻ z, G z ∂r + ∫⁻ z, G z ∂r := by
        rw [lintegral_add_left (by fun_prop)]
        congr 1
        · rw [lintegral_prod (fun p : Phase d × Phase d => G p.1)
            (hGm.comp measurable_fst).aemeasurable]; simp
        · rw [lintegral_prod (fun p : Phase d × Phase d => G p.2)
            (hGm.comp measurable_snd).aemeasurable]; simp
    _ = ∫⁻ z, 2 * G z ∂r := by rw [lintegral_const_mul _ hGm, two_mul]

/-- Choice of the radius `R` (replaces the explicit rates of eq:residual). -/
theorem restore_near_small (hd : 1 ≤ d) {W : Pos d → ℝ}
    (hW1 : ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (W u) ≠ ⊤) {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ Mρ * ∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u) ≤ η := by
  by_cases hM0 : Mρ = 0
  · exact ⟨1, one_pos, by simp [hM0]⟩
  have hη' : η / Mρ ≠ 0 := (ENNReal.div_pos hη.ne' hMρ).ne'
  obtain ⟨δ, hδ, hS⟩ := exists_pos_setLIntegral_lt_of_measure_lt hW1 hη'
  obtain ⟨δ', hδ'0, hδ'⟩ := exists_between hδ
  have hV : volume (ball (0 : Pos d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨R₀, hR₀, hsm⟩ := restore_small_const hV hδ'0
  set R : ℝ := min (R₀ / 2) 1 with hRdef
  have hR : 0 < R := lt_min (by linarith) one_pos
  refine ⟨R, hR, ?_⟩
  have hvol : volume (ball (0 : Pos d) R) < δ := by
    rw [Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin]
    calc ENNReal.ofReal (R ^ d) * volume (ball (0 : Pos d) 1)
        ≤ ENNReal.ofReal R * volume (ball (0 : Pos d) 1) := by
          gcongr; exact pow_le_of_le_one hR.le (min_le_right _ _) (by omega)
      _ ≤ δ' := hsm R hR (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      _ < δ := hδ'
  have hsub : ball (0 : Pos d) R ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hlt := hS (ball 0 R) ((Measure.restrict_apply_le _ _).trans_lt hvol)
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hsub] at hlt
  calc Mρ * ∫⁻ u in ball (0 : Pos d) R, ENNReal.ofReal (W u) ≤ Mρ * (η / Mρ) := by
        gcongr
    _ = η := ENNReal.mul_div_cancel' (fun h => absurd h hM0) (fun h => absurd h hMρ)

theorem restore_ofReal_abs_le (t : ℝ) :
    ENNReal.ofReal |t| ≤ ENNReal.ofReal t + ENNReal.ofReal (-t) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact le_self_add
  · rw [abs_of_nonpos h]; exact le_add_self

/-- R8: `E_{r^{⊗N}} |H_N - E| ≤ |E| + ∫|v|² r + ∬ W₊ r r + ∬ W₋ r r` (l.4993-4999). -/
theorem restore_energy_bound {N : ℕ} (r : Measure (Phase d)) [IsProbabilityMeasure r]
    {W : Pos d → ℝ} (hWm : Measurable W) (E : ℝ) :
    ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          W ((Z p.1).1 - (Z p.2).1) - E| ∂(Measure.pi fun _ : Fin N => r) ≤
      ENNReal.ofReal |E| + ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r +
        (∫⁻ p : Phase d × Phase d, ENNReal.ofReal (W (p.1.1 - p.2.1)) ∂(r.prod r) +
          ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r)) := by
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2) with hS
  set a : ℝ := (2 * (N : ℝ))⁻¹ with ha_def
  set b : ℝ := ((N : ℝ) ^ 2)⁻¹ with hb_def
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set F : Phase d × Phase d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (W (q.1.1 - q.2.1)) + ENNReal.ofReal (-W (q.1.1 - q.2.1)) with hF
  have hFm : Measurable F := (restore_measurable_pairW hWm).add (restore_measurable_pairW_neg hWm)
  have hkm : Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.norm.pow_const 2)
  set K : Config d N → ℝ≥0∞ := fun Z => ∑ i, ENNReal.ofReal (‖(Z i).2‖ ^ 2) with hK
  set Wp : Config d N → ℝ≥0∞ := fun Z => ∑ p ∈ S, F (Z p.1, Z p.2) with hWp
  have hKm : Measurable K :=
    Finset.measurable_sum _ fun i _ => hkm.comp (measurable_pi_apply i)
  have hpm : ∀ p : Fin N × Fin N, Measurable fun Z : Config d N => (Z p.1, Z p.2) :=
    fun p => (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
  have hWpm : Measurable Wp := Finset.measurable_sum _ fun p _ => hFm.comp (hpm p)
  have hpt : ∀ Z : Config d N,
      ENNReal.ofReal |a * ∑ i, ‖(Z i).2‖ ^ 2 + b * ∑ p ∈ S, W ((Z p.1).1 - (Z p.2).1) - E| ≤
        ENNReal.ofReal |E| + ENNReal.ofReal a * K Z + ENNReal.ofReal b * Wp Z := by
    intro Z
    have hs1 : 0 ≤ ∑ i, ‖(Z i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    have hs3 : 0 ≤ ∑ p ∈ S, |W ((Z p.1).1 - (Z p.2).1)| :=
      Finset.sum_nonneg fun p _ => abs_nonneg _
    have hy : |b * ∑ p ∈ S, W ((Z p.1).1 - (Z p.2).1)| ≤
        b * ∑ p ∈ S, |W ((Z p.1).1 - (Z p.2).1)| := by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have h1 : |a * ∑ i, ‖(Z i).2‖ ^ 2 + b * ∑ p ∈ S, W ((Z p.1).1 - (Z p.2).1) - E| ≤
        |E| + a * ∑ i, ‖(Z i).2‖ ^ 2 + b * ∑ p ∈ S, |W ((Z p.1).1 - (Z p.2).1)| := by
      have := mul_nonneg ha hs1
      rw [abs_le]; constructor <;> linarith [le_abs_self E, neg_abs_le E]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hb hs3),
      ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg ha hs1), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun p _ => abs_nonneg _)]
    gcongr
    exact Finset.sum_le_sum fun p _ => restore_ofReal_abs_le _
  have hKint : ∫⁻ Z, K Z ∂(Measure.pi fun _ : Fin N => r) =
      N * ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r := by
    simp only [hK]
    rw [lintegral_finsetSum]
    swap
    · intro i _; exact hkm.comp (measurable_pi_apply i)
    have : ∀ i : Fin N, ∫⁻ Z, ENNReal.ofReal (‖(Z i).2‖ ^ 2) ∂(Measure.pi fun _ : Fin N => r) =
        ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r := fun i =>
      (measurePreserving_eval (fun _ : Fin N => r) i).lintegral_comp hkm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hWint : ∫⁻ Z, Wp Z ∂(Measure.pi fun _ : Fin N => r) =
      S.card * ∫⁻ q, F q ∂(r.prod r) := by
    simp only [hWp]
    rw [lintegral_finsetSum]
    swap
    · intro p _; exact hFm.comp (hpm p)
    have : ∀ p ∈ S, ∫⁻ Z, F (Z p.1, Z p.2) ∂(Measure.pi fun _ : Fin N => r) =
        ∫⁻ q, F q ∂(r.prod r) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
      rw [← restore_map_pair_pi r hne, lintegral_map hFm (hpm p)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hFint : ∫⁻ q, F q ∂(r.prod r) =
      ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (W (p.1.1 - p.2.1)) ∂(r.prod r) +
        ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r) := by
    rw [hF, lintegral_add_left (restore_measurable_pairW hWm)]
  have haN : ENNReal.ofReal a * (N : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have hN : (0 : ℝ) < N := by exact_mod_cast h
      rw [ha_def, mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
  have hbS : ENNReal.ofReal b * (S.card : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : S.card ≤ N * N := by
        calc S.card ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
          _ = N * N := by simp
      calc (S.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast this
        _ = (N : ℝ) ^ 2 := by push_cast; ring
    rcases Nat.eq_zero_or_pos N with h | h
    · have : (S.card : ℝ) ≤ 0 := by simpa [h] using hcard
      have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith
    · have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      calc b * S.card ≤ b * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hcard hb
        _ = 1 := by rw [hb_def]; exact inv_mul_cancel₀ hN.ne'
  calc ∫⁻ Z, ENNReal.ofReal |a * ∑ i, ‖(Z i).2‖ ^ 2 + b * ∑ p ∈ S, W ((Z p.1).1 - (Z p.2).1) - E|
        ∂(Measure.pi fun _ : Fin N => r)
      ≤ ∫⁻ Z, (ENNReal.ofReal |E| + ENNReal.ofReal a * K Z + ENNReal.ofReal b * Wp Z)
          ∂(Measure.pi fun _ : Fin N => r) := lintegral_mono hpt
    _ = ENNReal.ofReal |E| + ENNReal.ofReal a * (N * ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r) +
          ENNReal.ofReal b * (S.card * ∫⁻ q, F q ∂(r.prod r)) := by
        rw [lintegral_add_right _ (hWpm.const_mul _), lintegral_add_right _ (hKm.const_mul _),
          lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hKm,
          lintegral_const_mul _ hWpm, hKint, hWint]
    _ ≤ ENNReal.ofReal |E| + 1 * ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r +
          1 * ∫⁻ q, F q ∂(r.prod r) := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
    _ = _ := by rw [one_mul, one_mul, hFint, add_assoc]

/-- R8 with `γ → 0` (l.4993-4999): uniformly in `N` and `r`. -/
theorem restore_energy_small (hd : 1 ≤ d) {f : Phase d → ℝ} (hf : IsProbDensity f) {Mρ : ℝ≥0∞}
    (hMρ : Mρ ≠ ⊤) (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ)
    (hkin : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤)
    {W : Pos d → ℝ} (hWm : Measurable W)
    (hW1 : ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (W u) ≠ ⊤)
    (hfar : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ u : Pos d, R ≤ ‖u‖ → W u ≤ C)
    {G : Phase d → ℝ≥0∞} (hGm : Measurable G) (hGi : ∫⁻ z, G z ∂(densMeas f) ≠ ⊤)
    (hG : ∀ z w : Phase d, ENNReal.ofReal (-W (z.1 - w.1)) ≤ G z + G w)
    (E : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ (N : ℕ) (r : Measure (Phase d)),
      IsProbabilityMeasure r → ENNReal.ofReal γ • r ≤ densMeas f →
      ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          W ((Z p.1).1 - (Z p.2).1) - E| ∂(Measure.pi fun _ : Fin N => r) ≤ ε := by
  set η : ℝ≥0∞ := ε / 2 / 2 with hη_def
  have hη : 0 < η := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨γ₁, hγ₁, h₁⟩ := restore_small_const (ENNReal.ofReal_ne_top (r := |E|)) hη
  obtain ⟨γ₂, hγ₂, h₂⟩ := restore_ui (G := fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2))
    (densMeas f)
    (ENNReal.measurable_ofReal.comp (measurable_snd.norm.pow_const 2)) hkin hη
  obtain ⟨R, hR, hnear⟩ := restore_near_small hd hW1 hMρ hη2
  obtain ⟨C, hC⟩ := hfar R hR
  obtain ⟨γ₃, hγ₃, h₃⟩ := restore_small_const (ENNReal.ofReal_ne_top (r := C)) hη2
  have hG2 : ∫⁻ z, 2 * G z ∂(densMeas f) ≠ ⊤ := by
    rw [lintegral_const_mul _ hGm]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hGi
  obtain ⟨γ₄, hγ₄, h₄⟩ := restore_ui (G := fun z : Phase d => 2 * G z) (densMeas f)
    (hGm.const_mul 2) hG2 hη
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄),
    fun γ hγ0 hγ N r hr hle => ?_⟩
  have g1 : γ < γ₁ := lt_of_lt_of_le hγ ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : γ < γ₂ := lt_of_lt_of_le hγ ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : γ < γ₃ := lt_of_lt_of_le hγ ((min_le_right _ _).trans (min_le_left _ _))
  have g4 : γ < γ₄ := lt_of_lt_of_le hγ ((min_le_right _ _).trans (min_le_right _ _))
  have hru : r univ ≤ 1 := by rw [measure_univ]
  have hpos := restore_pair_pos hf hMρ hρ hWm hC r hle
  have hneg := restore_pair_neg r hGm hG
  calc _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal |E| + ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r +
        (∫⁻ p : Phase d × Phase d, ENNReal.ofReal (W (p.1.1 - p.2.1)) ∂(r.prod r) +
          ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r))) := by
        gcongr; exact restore_energy_bound r hWm E
    _ = ENNReal.ofReal γ * ENNReal.ofReal |E| +
          ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂r +
        (ENNReal.ofReal γ * ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (W (p.1.1 - p.2.1)) ∂(r.prod r) +
          ENNReal.ofReal γ *
            ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (-W (p.1.1 - p.2.1)) ∂(r.prod r)) := by
        ring
    _ ≤ η + η + ((η / 2 + η / 2) + η) := by
        gcongr
        · exact h₁ γ hγ0 g1
        · exact h₂ γ hγ0 g2 r hru hle
        · exact hpos.trans (add_le_add hnear (h₃ γ hγ0 g3))
        · exact (by gcongr : ENNReal.ofReal γ * _ ≤ ENNReal.ofReal γ * _).trans
            (h₄ γ hγ0 g4 r hru hle)
    _ = ε := by
        rw [ENNReal.add_halves, hη_def, ENNReal.add_halves, ENNReal.add_halves,
          ENNReal.add_halves]

end KineticRiesz.Impl.LaneF
