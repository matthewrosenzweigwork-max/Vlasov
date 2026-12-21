module
public import KineticRiesz.Ext.SMean.Transfer
public import KineticRiesz.Ext.SMean.Costs
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T
variable {χ : Pos d → ℝ} {Kl : ℕ → Pos d → Pos d}

private theorem cost_norm {X D : Type} [MeasurableSpace X] [NormedAddCommGroup D]
    {μ : Measure X} {R : ℝ} {F : X → D}
    (h : eLpNorm F 1 μ ≤ ENNReal.ofReal R) :
    eLpNorm (fun x => ‖F x‖) 1 μ ≤ ENNReal.ofReal R := by
  have hi : MemLp F 1 μ := h.trans_lt ENNReal.ofReal_lt_top
  exact (eLpNorm_norm F hi.aestronglyMeasurable).trans_le h

theorem short_transfer (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) {α : ℝ} (hα : 1+s ≤ α) (hαx : α < ((d:ℝ)+1)/2)
    (m : ℕ → ℕ) (i : Fin k)
    (hm : Tendsto (fun n : ℕ => Real.sqrt (k+n:ℕ) * ((1/2:ℝ)^(m n))^((d:ℝ)-α)) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n => prodLaw f₀ (k+n) {Z | ε ≤ ∫⁻ u in Icc (0:ℝ) T,
      ENNReal.ofReal (shortCost K χ f T m i n (clampT T u)
        (particlePath (newtonField K) T Z (clampT T u)))}) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := short_pair hd hK2 hs hKb hr hw hf hT hsol hχ hα hαx
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (C * Real.sqrt (k+n:ℕ) * ((1/2:ℝ)^(m n))^((d:ℝ)-α))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero,mul_assoc] using
      (ENNReal.tendsto_ofReal (hm.const_mul C))
  refine cost_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol k _ (short_meas hK2 hsol hχ m i)
    (fun _ _ _ => norm_nonneg _) hlim ?_ ε hε
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact fun t => cost_norm (hb (m n) t (k+n) (by omega) (Fin.castAdd n i))
theorem smooth_transfer (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) (hKl : IsSmoothTruncation K χ Kl)
    (a : ℕ → ℕ) (i : Fin k) (ha : Tendsto a atTop atTop)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n => prodLaw f₀ (k+n) {Z | ε ≤ ∫⁻ u in Icc (0:ℝ) T,
      ENNReal.ofReal (smoothCost K χ Kl f T a i n (clampT T u)
        (particlePath (newtonField K) T Z (clampT T u)))}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => (1/2:ℝ)^(a n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp ha
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4*(1/2:ℝ)^(a n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h0.const_mul 4)
  refine cost_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol k _
    (smooth_meas hK2 hsol hχ hKl a i) (fun _ _ _ => norm_nonneg _) hlim ?_ ε hε
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro t
  have hpr := Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  have hρ := Impl.LaneE.Criterion.isProbDensity_of_continuous
    (hsol.regular _ t.2).1.continuous (hsol.nonneg _ t.2) hpr
  exact cost_norm (smooth_pair_l1 hρ hK2 hχ hKl (a n) (k+n) (by omega) (Fin.castAdd n i))
#print axioms smooth_transfer
#print axioms short_transfer
end KineticRiesz.Pro.Tagged
