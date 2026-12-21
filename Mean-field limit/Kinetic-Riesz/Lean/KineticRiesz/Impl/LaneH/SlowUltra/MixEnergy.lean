module
public import KineticRiesz.Impl.LaneH.SlowUltra.ProductEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.MixObservation
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz ProbabilityTheory
open KineticRiesz.Impl.LaneH
open scoped ENNReal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem product_energy_error_le {s : ℝ} (hs : 0 < s) {g : Phase d → ℝ}
    (hg : IsProbDensity g) (hgm : Measurable g) (hEg : VlasovEnergyFinite s g) (N : ℕ) :
    (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s g| ∂(prodLaw g N)) ≤
      ENNReal.ofReal (2*vlasovEnergy s g) := by
  have := LaneE.prodLaw_isProbabilityMeasure hg N
  obtain ⟨hi,hE⟩ := mean_particleEnergy_prod_le hs hg hgm hEg N
  have hHg := positive_vlasovEnergy_nonneg hs g
  have hI := hi.add (integrable_const (vlasovEnergy s g))
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal (particleEnergy s Z + vlasovEnergy s g) ∂(prodLaw g N) :=
      lintegral_mono fun Z => ENNReal.ofReal_le_ofReal
        (by rw [abs_sub_le_iff]; exact ⟨by linarith,by linarith [particleEnergy_nonnegative hs Z]⟩)
    _ = ENNReal.ofReal (∫ Z, particleEnergy s Z + vlasovEnergy s g ∂(prodLaw g N)) :=
      (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun Z =>
        add_nonneg (particleEnergy_nonnegative hs Z) hHg)).symm
    _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]; linarith

theorem measurable_product_energy_error (s : ℝ) {g : Ω → Phase d → ℝ}
    (hm : Measurable (Function.uncurry g)) {H : Ω → ℝ} (hEm : Measurable H) (N : ℕ) :
    Measurable (fun w => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-H w| ∂prodLaw (g w) N) := by
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  have : SigmaFinite (volume : Measure (Config d N)) := by rw [volume_pi]; infer_instance
  let D : Ω × Config d N → ℝ≥0∞ := fun p => ∏ i, ENNReal.ofReal (g p.1 (p.2 i))
  have hDm : Measurable D := Finset.measurable_prod _ fun i _ =>
    ENNReal.measurable_ofReal.comp (hm.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  let G : Ω × Config d N → ℝ≥0∞ := fun p => ENNReal.ofReal |particleEnergy s p.2-H p.1|
  have hwM : Measurable G :=
    (((particleEnergy_measurable s N).comp measurable_snd).sub (hEm.comp measurable_fst)).abs.ennreal_ofReal
  have he (w : Ω) : (∫⁻ Z, G (w,Z) ∂(prodLaw (g w) N)) = ∫⁻ Z, D (w,Z) * G (w,Z) := by
    have hwgm : Measurable (g w) := hm.comp (measurable_const.prodMk measurable_id)
    let pw : Config d N → Ω × Config d N := fun Z => (w,Z)
    have hpw : Measurable pw := measurable_const.prodMk measurable_id
    have hD : Measurable (D ∘ pw) := hDm.comp hpw
    have hG : Measurable (G ∘ pw) := hwM.comp hpw
    have heq : prodLaw (g w) N = volume.withDensity (D ∘ pw) := pi_densMeas_eq hwgm N
    change (∫⁻ Z, (G ∘ pw) Z ∂prodLaw (g w) N) = ∫⁻ Z, (D ∘ pw) Z * (G ∘ pw) Z
    rw [heq]
    exact lintegral_withDensity_eq_lintegral_mul (volume : Measure (Config d N)) hD hG
  change Measurable (fun w => ∫⁻ Z, G (w,Z) ∂prodLaw (g w) N)
  simp_rw [he]
  exact (hDm.mul hwM).lintegral_prod_right' 

/-- Average the original finite-particle energy, with the exact fixed
conditional law on each parameter. The tail estimate follows from the
exact finite-N product mean, rather than uniform per-packet bounds. -/
theorem mixture_energy_large {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (π : Measure Ω) [IsProbabilityMeasure π] {g : Ω → Phase d → ℝ}
    (hm : Measurable (Function.uncurry g))
    (hp : ∀ᵐ w ∂π, IsProbDensity (g w) ∧ Continuous (g w) ∧ HasCompactSupport (g w))
    (hEm : Measurable (fun w => vlasovEnergy s (g w))) (e : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : (∫⁻ w, ENNReal.ofReal |vlasovEnergy s (g w)-e| ∂π) ≤ ENNReal.ofReal ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N in atTop,
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-e| ∂(mixtureProduct π g N)) ≤ ENNReal.ofReal (ε+δ) := by
  let H : Ω → ℝ := fun w => vlasovEnergy s (g w)
  let E : ℕ → Ω → ℝ≥0∞ := fun N w => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-H w| ∂(prodLaw (g w) N)
  let B : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal (2*(|H w-e|+|e|))
  have hK (N : ℕ) : Measurable (fun w => prodLaw (g w) N) := measurable_pi_densMeas hm N
  have hmE (N : ℕ) : Measurable (E N) := measurable_product_energy_error s hm hEm N
  have hP (w : Ω) (hw : IsProbDensity (g w) ∧ Continuous (g w) ∧ HasCompactSupport (g w)) :=
    product_energyCond hd hs hsd hw.1 hw.2.1 hw.2.2
  have hBd (N : ℕ) : E N ≤ᵐ[π] B := by
    filter_upwards [hp] with w hw
    change (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-H w| ∂(prodLaw (g w) N)) ≤ ENNReal.ofReal (2*(|H w-e|+|e|))
    refine (product_energy_error_le hs hw.1 hw.2.1.measurable (hP w hw).1 N).trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*H w ≤ 2*(|H w-e|+|e|)
    have he : H w - e + e = H w := by ring
    have hA := abs_add_le (H w-e) e
    rw [he] at hA
    linarith [le_abs_self (H w)]
  have hFin : ∫⁻ w, B w ∂π ≠ ⊤ := by
    simp_rw [B,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    have hmA : Measurable (fun w => ENNReal.ofReal |H w - e|) := (hEm.sub measurable_const).abs.ennreal_ofReal
    have hmB : Measurable (fun w => ENNReal.ofReal |H w-e| + ENNReal.ofReal |e|) := hmA.add measurable_const
    rw [lintegral_const_mul _ hmB,
      lintegral_add_left hmA,
      lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hE.trans_lt ENNReal.ofReal_lt_top |>.ne,ENNReal.ofReal_ne_top⟩)
  have hLim : Tendsto (fun N => ∫⁻ w, E N w ∂π) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence (μ := π) (f := fun _ => 0) B hmE hBd hFin
        (hp.mono fun w hw => (hP w hw).2.2))
  filter_upwards [hLim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.mpr hδ))] with N hN
  have ht (w : Ω) : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-e| ∂(prodLaw (g w) N) ≤
      E N w + ∫⁻ _ : Config d N, ENNReal.ofReal |H w-e| ∂(prodLaw (g w) N) := by
    dsimp only [E]
    rw [← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun Z => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    have he : particleEnergy s Z - H w + (H w-e) = particleEnergy s Z-e := by ring
    exact ENNReal.ofReal_le_ofReal (he ▸ abs_add_le (particleEnergy s Z-H w) (H w-e))
  have hMe : Measurable (fun Z : Config d N => ENNReal.ofReal |particleEnergy s Z-e|) :=
    (((particleEnergy_measurable s N).sub_const e).abs).ennreal_ofReal
  rw [mixtureProduct,Measure.lintegral_bind (hK N).aemeasurable hMe.aemeasurable]
  calc
    _ ≤ ∫⁻ w, E N w + ENNReal.ofReal |H w-e| ∂π := by
      apply lintegral_mono_ae
      filter_upwards [hp] with w hw
      have := LaneE.prodLaw_isProbabilityMeasure hw.1 N
      simpa only [lintegral_const,measure_univ,mul_one] using ht w
    _ ≤ _ := by
      rw [lintegral_add_left (hmE N),ENNReal.ofReal_add hε hδ.le,add_comm (ENNReal.ofReal ε)]
      exact add_le_add hN hE
end KineticRiesz.Impl.LaneH.SlowUltra
