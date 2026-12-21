module

public import KineticRiesz.Pro.EstMomentBase
public import KineticRiesz.Frozen.LaneF.TransKernel

/-!
# LE-18e. Second moments of the dyadic comparison-flow majorants

The three statements follow the v3 interface of lane T. They share one radius,
chosen using the time buffer and the two-time grid estimate, before M.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

open Classical in
theorem compFlow_e13 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₃ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
        ∫⁻ z, ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ i t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b))) ∧
      ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u) p.1).1 (Ψ j t (t + u) p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) *
          ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u') p.1).1 (Ψ j t (t + u') p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (K₃ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨K, δ, Rb, M₀, B, e, N₁, -, -, -, -, hTC⟩ :=
    LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid
      hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨r₀, hr₀, C, hC, N₂, hgridtwo⟩ :=
    compFlow_gridtwo d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid
      hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  have hgap : 0 < Tst - T := sub_pos.mpr hTT
  refine ⟨min (1 / 2) (min (r₀ ^ 2) ((Tst - T) ^ 2)), by positivity, ?_⟩
  intro M hM
  let V := (volume (Metric.closedBall (0 : Phase d) Rb)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hc := (bump_c_pos hbump).le
  refine ⟨Moments.bound c C M V, Moments.bound (Moments.weightBound c) (V * C) M (V * V),
      Moments.bound_nonneg hc hC hM hV, Moments.bound_nonneg (Moments.weightBound_nonneg hc)
        (mul_nonneg hV hC) hM (mul_nonneg hV hV), max N₁ N₂, ?_⟩
  intro N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu'
  have hN1 := (max_le_iff.mp hN).1
  have hN2 := (max_le_iff.mp hN).2
  have ht' : t ∈ Icc 0 Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have h0T : (0 : ℝ) ∈ Icc 0 Tst := ⟨le_rfl, ht'.1.trans ht'.2⟩
  have hb2 := (le_min_iff.mp hbb).1
  have hb1 : b ≤ 1 := by linarith
  have hbr : Real.sqrt b ≤ r₀ :=
    Real.sqrt_le_iff.mpr ⟨hr₀.le, (le_min_iff.mp (le_min_iff.mp hbb).2).1⟩
  have hbt : Real.sqrt b ≤ Tst - T :=
    Real.sqrt_le_iff.mpr ⟨hgap.le, (le_min_iff.mp (le_min_iff.mp hbb).2).2⟩
  have htime : ∀ v ∈ Ioc 0 (Real.sqrt b), t + v ∈ Icc 0 Tst := by
    intro v hv
    exact ⟨add_nonneg ht.1 hv.1.le, by linarith [hv.2, ht.2]⟩
  have hsep : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ w ∈ Ioc 0 (Real.sqrt b), |w - v| ≤ Real.sqrt b := by
    intro v hv w hw
    exact abs_le.mpr ⟨by linarith [hw.1, hv.2], by linarith [hv.1, hw.2]⟩
  let p : ℝ := ((d - q : ℕ) : ℝ)
  have hak : b ^ p ≤ kerMin p ((u' - u) / b) :=
    Moments.kerMin_lower (by unfold p; positivity) hb hb1
      ((hsep u hu u' hu').trans (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hb1⟩))
  have hf₀ : Continuous f₀ := (bump_contDiff hbump (n := 0)).continuous
  have hρ : ∀ l, Measurable (compDens f₀ Ψ l t) :=
    fun l => (hf₀.comp (hΨ.flow_continuous l t ht' 0 h0T)).measurable
  have hvol : ∀ l, volume {z | compDens f₀ Ψ l t z ≠ 0} ≤ ENNReal.ofReal V := by
    intro l
    apply le_trans _ (le_of_eq (ENNReal.ofReal_toReal
      (show volume (Metric.closedBall (0 : Phase d) Rb) ≠ ⊤ from measure_closedBall_lt_top.ne)).symm)
    apply measure_mono
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (((hTC N hN1 Ψ hΨ l).1 t ht').1 z hz).2
  let P := fun (v : ℝ) (z : Phase d × Phase d) =>
    gridDist q hq (Ψ i t (t + v) z.1).1 (Ψ j t (t + v) z.2).1 ≤ 2 * b
  have hmeas : ∀ v ∈ Ioc 0 (Real.sqrt b), MeasurableSet {z | P v z} := by
    intro v hv
    have hg : Continuous (fun r : Pos d × Pos d => gridDist q hq r.1 r.2) :=
      (lipschitzWith_gridDist q hq).continuous
    have hi := hΨ.flow_continuous i t ht' (t + v) (htime v hv)
    have hj := hΨ.flow_continuous j t ht' (t + v) (htime v hv)
    have hcont : Continuous (fun z : Phase d × Phase d =>
        gridDist q hq (Ψ i t (t + v) z.1).1 (Ψ j t (t + v) z.2).1) :=
      hg.comp ((hi.fst.comp continuous_fst).prodMk (hj.fst.comp continuous_snd))
    exact (isClosed_le hcont continuous_const).measurableSet
  have htwo : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ w ∈ Ioc 0 (Real.sqrt b), ∀ y,
      compDens f₀ Ψ j t y ≠ 0 →
      volume {x | compDens f₀ Ψ i t x ≠ 0 ∧ P v (x,y) ∧ P w (x,y)} ≤
        ENNReal.ofReal (C * b ^ p * kerMin p ((w - v) / b)) :=
    fun v hv w hw => hgridtwo N hN2 Ψ hΨ i j t ht' v w hv.1.le hw.1.le
      (htime v hv).2 (htime w hw).2 ((hsep v hv w hw).trans hbr) b hb hb2
  have hone : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ y,
      compDens f₀ Ψ j t y ≠ 0 →
      volume {x | compDens f₀ Ψ i t x ≠ 0 ∧ P v (x,y)} ≤ ENNReal.ofReal (C * b ^ p) := by
    intro v hv y hy
    simpa only [and_self, sub_self, zero_div, kerMin_zero', mul_one] using htwo v hv v hv y hy
  exact Moments.two hbump (Ψ i t 0) (Ψ j t 0) (hρ i) (hρ j) hC hM hV hΛ
    (Real.rpow_nonneg hb.le p) hak (hvol i) (hvol j) (P u) (P u')
    (hmeas u hu) (hmeas u' hu') (htwo u hu u' hu') (hone u hu) (hone u' hu')

open Classical in
theorem compFlow_e1 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
        ∫⁻ z, ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ i t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := compFlow_e13 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
    nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, K₃, hK₁, hK₃, N₀, hN₀⟩ := hM M hM0
  exact ⟨K₁, hK₁, N₀, fun N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' =>
    (hN₀ N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu').1⟩

open Classical in
theorem compFlow_e2 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
        ∫⁻ z', ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ j t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := compFlow_e1 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
    nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, hK₁, N₀, hN₀⟩ := hM M hM0
  refine ⟨K₁, hK₁, N₀, ?_⟩
  intro N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' z hz
  have hswap := hN₀ N hN Ψ hΨ j i t ht b hb hbb Λ hΛ u hu u' hu' z hz
  refine le_trans (le_of_eq ?_) hswap
  apply lintegral_congr
  intro z'
  rw [KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq (Ψ i t (t + u) z).1,
      KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq (Ψ i t (t + u') z).1]

open Classical in
theorem compFlow_e3 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u) p.1).1 (Ψ j t (t + u) p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) *
          ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u') p.1).1 (Ψ j t (t + u') p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := compFlow_e13 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
    nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, K₃, hK₁, hK₃, N₀, hN₀⟩ := hM M hM0
  exact ⟨K₃, hK₃, N₀, fun N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' =>
    (hN₀ N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu').2⟩

#print axioms compFlow_e1
#print axioms compFlow_e2
#print axioms compFlow_e3

end KineticRiesz.Impl.LaneT.LemEst
