module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughUnitLip
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughSmoothVelocity
public import KineticRiesz.Impl.LaneE.X5cMu

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The same short time controls the actual velocity and force seminorm for
every compact smooth minorant. This does not start from a rough solution. -/
theorem short_above (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hsabove : (d : ℝ) - 2 < s) {g : Phase d → ℝ} (hS : slabHeight g < ⊤)
    {ΛF : ℝ≥0∞} (hΛF : ΛF ≠ ⊤) :
    ∃ (T : ℝ) (L : ℝ≥0), 0 < T ∧ ∀ μ : Phase d → ℝ,
      IsProbDensity μ → (∀ z, μ z ≤ 2 * g z) →
      (∑' ν, KineticRiesz.Impl.IntFlow.slabLip μ ν) ≤ ΛF →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ → HasCompactSupport μ →
      ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 μ 0 b f →
      ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ 1 / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) b, LipschitzWith L (rieszField s ((pushDensity μ Φ t).map Prod.fst))) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  obtain ⟨T₀,hT₀,hshort⟩ := short_smooth_increment hd hs0 hs1 hS (c := 2) (by norm_num)
  let R := densPConst g 2 (1 / 2)
  let B : ℝ≥0 := ⟨superB d s R 1, superB_nonneg hs1 R 1⟩
  let Λρ := 2 * (ΛF.toReal * (volume (closedBall (0 : Pos d)
    (Real.sqrt (∑ _i : Fin d, (4 : ℝ) ^ 2)))).toReal)
  have hΛρ : 0 ≤ Λρ := by dsimp [Λρ]; positivity
  let K : ℝ≥0 := (unitConst d s R Λρ).toNNReal
  let L : ℝ≥0 := max (K + 1) (2 * B)
  let A : ℝ := max 1 L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := min T₀ (min (1 / ((B : ℝ) + 1)) (Real.log 2 / (A + 1)))
  have hT : 0 < T := lt_min hT₀ (lt_min (by positivity) (by positivity))
  have hTB : (B : ℝ) * T ≤ 1 := by
    have hh := (min_le_right T₀ _).trans (min_le_left (1 / ((B : ℝ) + 1)) (Real.log 2 / (A + 1)))
    have hm := (le_div_iff₀ (by positivity : 0 < (B : ℝ) + 1)).1 hh
    nlinarith
  have hTA : A * T ≤ Real.log 2 := by
    have hh := (min_le_right T₀ _).trans (min_le_right (1 / ((B : ℝ) + 1)) (Real.log 2 / (A + 1)))
    have hm := (le_div_iff₀ (by positivity : 0 < A + 1)).1 hh
    nlinarith
  refine ⟨T,L,hT,?_⟩
  intro μ hμ hμg hμΛ hsm hcs b hb hbT f hf Φ hΦ
  obtain ⟨h,L',hL'⟩ := char_and_lip_of_smooth hs0 hs1 hμ.1 hcs hb hf hΦ
  have hμm := hsm.continuous.measurable
  have hV := hshort μ hμ hμm hμg hb.le (hbT.trans (min_le_left _ _)) h ⟨L',hL'⟩
  have hM := X5c.mass_le_one hμ
  obtain ⟨R',hR'⟩ := h.density_bound
  have hB' := field_bound_sol hd1 hs0 hs1 h hM hR'
  have hR : ∀ t ∈ Icc (0 : ℝ) b, (pushDensity μ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume :=
    fun t ht => X5c.map_fst_le_densP_gen h hL' hB' (by norm_num) hS hμm hμg ht (hV t ht)
  have hB : ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ‖rieszField s ((pushDensity μ Φ t).map Prod.fst) x‖ ≤ B :=
    field_bound_sol hd1 hs0 hs1 h hM hR
  obtain ⟨Lμ,hLμ⟩ := (hsm.of_le (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)).lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨Rμ,hRμ⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hRμ' : ∀ z, Rμ < ‖z‖ → μ z = 0 := fun z hz => by
    by_contra hne
    exact hz.not_ge (mem_closedBall_zero_iff.1 (hRμ (subset_tsupport _ hne)))
  have hsupμ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (μ z)) < ⊤ := by
    have hh := X5c.slabSup_div_le (u := fun z => μ z / 2) (a := (1 / 2 : ℝ)) le_rfl
      (fun z => div_nonneg (hμ.1 z) (by norm_num))
      (fun z => (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hμg z))
    have ee (z : Phase d) : (μ z / 2) / (1 / 2 : ℝ) = μ z := by ring
    simp only [ee] at hh
    exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS)
  let E := fun t => rieszField s ((pushDensity μ Φ t).map Prod.fst)
  let S := fun t : ℝ => ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → ‖E t x - E t x'‖ ≤ K * ‖x - x'‖
  let W := fun t : ℝ => ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → ‖E t x - E t x'‖ ≤ (K + 1 : ℝ≥0) * ‖x - x'‖
  have hSW : ∀ t, S t → W t := fun t ht x x' hx =>
    (ht x x' hx).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
  obtain ⟨η,hη,hcont⟩ := X5c.unitLip_cont hd hs0 hs hsabove hμ.1 hμ.2.1 hLμ hRμ' hsupμ
    (lt_of_le_of_lt hμΛ hΛF.lt_top) h 1 zero_lt_one
  have himp : ∀ τ ∈ Icc (0 : ℝ) b, (∀ t ∈ Icc (0 : ℝ) τ, W t) → ∀ t ∈ Icc (0 : ℝ) τ, S t := by
    intro τ hτ hw t ht x x' hxx
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) b := Icc_subset_Icc_right hτ.2
    have hτT := hτ.2.trans hbT
    have hτB := (mul_le_mul_of_nonneg_left hτT B.coe_nonneg).trans hTB
    have hτA := (mul_le_mul_of_nonneg_left hτT hA).trans hTA
    have hτexp := (Real.exp_le_exp.2 hτA).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
    have hLip : ∀ u ∈ Icc (0 : ℝ) τ, LipschitzWith L (E u) := fun u hu =>
      X5c.lipschitzWith_of_unit (hw u hu) (hB u (hsub hu))
    exact unit_at_time hd hs0 hs hsabove hΛF hΛρ (X5c.isRieszCharSol_mono h hτ.2) hμ.1 hμ.2.1 hμm hM
      hsupμ hμΛ (fun u hu => hR u (hsub hu)) hLip (fun u hu => hB u (hsub hu)) le_rfl
      (lipVBound_short hτ.1 hτB hτexp) ht x x' hxx
  have hS0 : S 0 := by
    intro x x' hxx
    exact unit_at_time hd hs0 hs hsabove hΛF hΛρ (X5c.isRieszCharSol_mono h hb.le) hμ.1 hμ.2.1 hμm hM
      hsupμ hμΛ (fun v hv => hR v ⟨hv.1,hv.2.trans hb.le⟩)
      (fun v hv => hL' v ⟨hv.1,hv.2.trans hb.le⟩)
      (fun v hv => hB v ⟨hv.1,hv.2.trans hb.le⟩) le_rfl
      (lipVBound_short (T := 0) le_rfl (by simp) (by simp)) ⟨le_rfl,le_rfl⟩ x x' hxx
  have hstep : ∀ τ ∈ Icc (0 : ℝ) b, S τ → ∀ t ∈ Icc (0 : ℝ) b, τ ≤ t → t ≤ τ + η → W t := by
    intro τ hτ hstrong t ht hτt hηt x x' hxx
    have hadd : E t x - E t x' =
        (E τ x - E τ x') + ((E t x - E τ x) - (E t x' - E τ x')) := by abel
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    have hc := hcont τ hτ t ht (by rw [abs_of_nonneg (sub_nonneg.2 hτt)]; linarith) x x' hxx
    have hh := add_le_add (hstrong x x' hxx) hc
    push_cast
    convert hh using 1; ring
  have hdone := X5c.boot_induct hb.le hη S W hSW hS0 hstep himp
  exact ⟨hV,fun t ht => X5c.lipschitzWith_of_unit (hSW t (hdone t ht)) (hB t ht)⟩

end KineticRiesz.Impl.LaneF.ContinuumUltra
