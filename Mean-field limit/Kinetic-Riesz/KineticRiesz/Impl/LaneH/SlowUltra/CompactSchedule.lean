module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactClosing
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactSetup
public import KineticRiesz.LaneG.FailureAssemblyLim
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling InformationTheory
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem choose_small_mix (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ γ : ℝ, 0 < γ ∧ γ < a ∧ (k:ℝ)*γ*Real.log (1/γ) < b := by
  have h := tendsto_mul_log_one_div (γ := id) (l := 𝓝 (0:ℝ)) tendsto_id
  have hh := (tendsto_const_nhds (x := (k:ℝ))).mul h
  rw [mul_zero] at hh
  have hh' : Tendsto (fun γ : ℝ => (k:ℝ)*γ*Real.log (1/γ)) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,mul_assoc] using hh
  have hA : ∀ᶠ γ : ℝ in 𝓝 0, γ < a := Iio_mem_nhds ha
  have hB := hh'.eventually (Iio_mem_nhds hb)
  have hAB := (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) (hA.and hB)
  have hpos : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ := self_mem_nhdsWithin
  exact (hpos.and hAB).exists

/-- At a fixed target and time, choose a restoring weight before the packet
radius and enforce arbitrarily small energy and block errors for that *same* law. -/
theorem PreparedCompact.small_stages {s : ℝ} (hd : 3 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hlife : EqLifeRange d s) (P : PreparedCompact d (by omega : 2 ≤ d) s)
    (hPOC : ∀ (g : Phase d → ℝ) (F : ℝ → Phase d → ℝ),
      IsProbDensity g → ContDiff ℝ ∞ g → HasCompactSupport g → IsUniqueSmoothSol s g 0 P.T F →
      Tendsto (productMeanAt s P.hT.le (fun z => P.φ z.1) g) atTop (𝓝 (∫ z, P.φ z.1 * F P.T z)))
    {a : ℝ} (ha : 0 < a) (hr : P.T^2 * a^(s+2) = 1) (k : ℕ)
    {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ) :
    let g := pushDens (phaseScale d ha.ne' (mul_pos ha P.hT).ne') P.f
    let φ' : Pos d → ℝ := fun x => P.φ (a⁻¹ • x)
    ∃ C : ℝ, ∀ᶠ N in atTop, ∃ q : Config d N → ℝ,
      IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas g) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂(densLaw q)) ≤
        ENNReal.ofReal θ ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2 + Δ) ∧
      (∀ j ≤ k, ∀ hj : j ≤ N, klDiv (margLE j hj (densLaw q)) (prodLaw g j) ≤
        ENNReal.ofReal θ) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C) := by
  intro g φ'
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hfcc : IsCcProbDensity P.f := ⟨P.hfC,P.hfK,P.hf.1,P.hf.2.2⟩
  have hgcc : IsCcProbDensity g := isCcProbDensity_pushDens _ hfcc
  have hg := isProbDensity_of_isCcProbDensity hgcc
  have hgc := hgcc.1.continuous
  obtain ⟨Mρ,hMρ,hρ⟩ := spatialDensityL_bdd_of_cc hgc hgcc.2.1
  let η := min (θ/8) (Δ/8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η ≤ θ/8 := min_le_left _ _
  have hη₂ : η ≤ Δ/8 := min_le_right _ _
  obtain ⟨γ₀,hγ₀,hRestore⟩ := restore_energy (Or.inl ⟨hs,hsd⟩) hg hMρ (ae_of_all _ hρ)
    (kineticPart_ne_top_of_cc hgc hgcc.2.1) (logMoment_ne_top_of_cc hgc hgcc.2.1 hg.1)
    (vlasovEnergy s g) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨γ,hγ,hγBound,hγKl⟩ := choose_small_mix k
    (show 0 < min γ₀ (min 1 (Δ/8)) from lt_min hγ₀ (lt_min zero_lt_one (by positivity)))
    (show 0 < θ/8 by positivity)
  have hγ₁ : γ < γ₀ := hγBound.trans_le (min_le_left _ _)
  have hγ₂ : γ < 1 := hγBound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₃ : γ < Δ/8 := hγBound.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let A := (a*P.T)^2
  let B := P.a*(P.L:ℝ)*(1+2*(vlasovEnergy s P.f+2))
  have hA : 0 ≤ A := sq_nonneg _
  have hE : 0 ≤ vlasovEnergy s P.f := positive_vlasovEnergy_nonneg hs _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg P.ha.le (NNReal.coe_nonneg _)) (by positivity)
  let ε := min γ (min (θ/(8*(A+1))) (Δ/(8*(B+1))))
  have hε : 0 < ε := lt_min hγ (lt_min (by positivity) (by positivity))
  have hεγ : ε ≤ γ := min_le_left _ _
  have hε₁ : ε ≤ 1 := hεγ.trans hγ₂.le
  have hεA : ε ≤ θ/(8*(A+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεB : ε ≤ Δ/(8*(B+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hAε : ε*(8*(A+1)) ≤ θ := (le_div_iff₀ (by positivity : 0 < 8*(A+1))).1 hεA
  have hBε : ε*(8*(B+1)) ≤ Δ := (le_div_iff₀ (by positivity : 0 < 8*(B+1))).1 hεB
  obtain ⟨t⟩ := P.stages k ε hε
  have hObs : P.a*(P.L:ℝ)*t.h*(1+2*(vlasovEnergy s P.f+2*ε)) ≤ B*ε := by
    dsimp only [B]
    rw [mul_right_comm (P.a*↑P.L) (1+2*(vlasovEnergy s P.f+2))]
    have hL : 0 ≤ P.a * (P.L:ℝ) := mul_nonneg P.ha.le (NNReal.coe_nonneg _)
    gcongr
    · exact t.hsmall.le
    · linarith
  have hr' (N : ℕ) (hN : 0 < N) (Q : Measure (Config d N)) [IsProbabilityMeasure Q]
      (hdom : (ENNReal.ofReal (1-γ) • Q).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas g) :
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g|
         ∂(restoreQ hN g (ENNReal.ofReal (1-γ) • Q) γ)) ≤
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂Q) + ENNReal.ofReal η := by
    apply (hRestore γ hγ hγ₁ hγ₂ N hN Q hdom).trans
    exact add_le_add_left (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))) _
  obtain ⟨C,hQ⟩ := t.smooth_assembly hd hs P.hT hlife hε hfcc P.hG
      P.hψ P.hψc P.hodd P.hχ.continuous P.hχc P.hχ1 P.ha.le P.hφ P.hφ01 hPOC
      ha hr hεγ hγ₂ hη hε hη.le hr'
  refine ⟨C,hQ.mono fun N h => ?_⟩
  obtain ⟨q,hq,hMarg,hEnergy,hTest,hKL,hFull⟩ := h
  refine ⟨q,hq,hMarg,?_,?_,?_,hFull⟩
  · refine hEnergy.trans (ENNReal.ofReal_le_ofReal ?_)
    change A*(ε+ε)+η+η ≤ θ
    nlinarith
  · intro hN
    refine (hTest hN).trans ?_
    nlinarith [hObs]
  · intro j hj hjN
    refine (hKL j hj hjN).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

end KineticRiesz.Impl.LaneH.SlowUltra
