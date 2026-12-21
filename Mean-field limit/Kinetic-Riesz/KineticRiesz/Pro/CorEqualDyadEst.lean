module
public import KineticRiesz.Pro.CorEqualDyadMoments
public import KineticRiesz.Pro.CorEqualFlowExist
public import KineticRiesz.Pro.EstAverage

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Pro.Est KineticRiesz.Impl.LaneA.LemEstAssembly

variable {β : ℝ}

open Classical in
theorem exact_le18 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        Real.sqrt (bst / 2 ^ k) ≤ Tst - T →
        eLpNorm (fun p : Phase d × Phase d =>
            avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) +
          eLpNorm (fun p : Phase d × Phase d =>
            gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
        eLpNorm (fun p : Phase d × Phase d =>
            avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) ∧
        (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
          eLpNorm (fun z => avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) +
            eLpNorm (fun z => gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z => avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          eLpNorm (fun z' => avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) +
            eLpNorm (fun z' => gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z' => avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) := by
  intro Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Hk, bk, hbk, hk⟩ :=
    exact_kernel_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Ht, bt, hbt, htime⟩ :=
    exact_le10f d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨b₁, hb₁, h13⟩ :=
    exact_moment13 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨b₂, hb₂, h2⟩ :=
    exact_moment2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨max 0 (max Hk Ht), min 1 (min (min bk bt) (min b₁ b₂)), by positivity, ?_⟩
  intro H hH' bst hbst hb' φ φfar hφ
  obtain ⟨hH,hHH⟩ := max_le_iff.mp hH'
  obtain ⟨hHk,hHt⟩ := max_le_iff.mp hHH
  obtain ⟨hb1,hbb⟩ := le_min_iff.mp hb'
  obtain ⟨hkb,htb⟩ := le_min_iff.mp (le_min_iff.mp hbb).1
  obtain ⟨hb1',hb2'⟩ := le_min_iff.mp (le_min_iff.mp hbb).2
  obtain ⟨C, M, hC, hM, Nk, hKer⟩ := hk H hHk bst hbst hkb φ φfar hφ
  obtain ⟨Nt,hInt⟩ := htime H hHt bst hbst htb φ φfar hφ
  obtain ⟨K₁,K₃,hK₁,hK₃,N₁,hm13⟩ := h13 M hM
  obtain ⟨K₂,hK₂,N₂,hm2⟩ := h2 M hM
  let p := ((d - q : ℕ) : ℝ)
  have hp' : 1 < p := by unfold p; exact_mod_cast (show 1 < d - q from hp)
  let D := max (max 3 (2 * (6 * C) * kerFactor p K₃))
    (max (2 * logCoeff C H * kerFactor p K₁) (2 * logCoeff C H * kerFactor p K₂))
  obtain ⟨hD3,hDj⟩ := max_le_iff.mp (show max 3 (2 * (6 * C) * kerFactor p K₃) ≤ D from le_max_left _ _)
  obtain ⟨hD1,hD2⟩ := max_le_iff.mp (show max (2 * logCoeff C H * kerFactor p K₁)
    (2 * logCoeff C H * kerFactor p K₂) ≤ D from le_max_right _ _)
  refine ⟨D, max (max Nk Nt) (max N₁ N₂), ?_⟩
  intro N hN Ψ hΨ i j hij t ht k hwin
  obtain ⟨hNk,hNt⟩ := max_le_iff.mp (max_le_iff.mp hN).1
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp (max_le_iff.mp hN).2
  let b := bst / 2 ^ k
  have hb : 0 < b := by unfold b; positivity
  have hbst' : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbsmall := hbst'.trans hb1
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hwin' : t + Real.sqrt b ≤ Tst := by linarith [ht.2]
  have hpt : PointBounds s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t C M :=
    hKer N hNk Ψ hΨ i j hij t ht b hb hbst'
  have hint : TimeInt s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t :=
    hInt N hNt Ψ hΨ i j hij t ht k
  have he13 := hm13 N hN₁ Ψ hΨ i j t ht b hb (hbst'.trans hb1')
  have he2 := hm2 N hN₂ Ψ hΨ i j t ht b hb (hbst'.trans hb2')

  have hdom := fun z z' => @dominate d q N (count β q N) hq s c H t b f₀ h χ φ (side β N q) Ψ i j
    C M hbump hC hM hH hb hbsmall hpt z z'
  let νi := densMeas (compDens f₀ Ψ i t)
  let νj := densMeas (compDens f₀ Ψ j t)
  have : SFinite νi := by unfold νi densMeas; infer_instance
  have : SFinite νj := by unfold νj densMeas; infer_instance
  have hi := ae_compDens_pos hΨ htT i
  have hj := ae_compDens_pos hΨ htT j
  have hw : Measurable (fun x : Phase d × Phase d => weight h Ψ i j t x.1 x.2) :=
    meas_weight hΨ htT hbump.1.continuous i j
  have hpos : ∀ᵐ x ∂(νi.prod νj), 0 < compDens f₀ Ψ i t x.1 ∧ 0 < compDens f₀ Ψ j t x.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hi).and (Measure.quasiMeasurePreserving_snd.ae hj)
  have hjoint := pair_estimate hΨ htT hwin' hb hbsmall hp' hbump hχ.continuous hφ.1.continuous
    hC hM hH hpt hint hK₃ (by positivity) hDj measurable_fst measurable_snd hw hpos
    (fun x hx hy => (hdom x.1 x.2 hx hy).1)
    (fun Λ hΛ u hu v hv => (he13 Λ hΛ u hu v hv).2)
  have hB : 0 ≤ logCoeff C H * (1 + Real.log N) ^ 3 := by
    have := Real.log_natCast_nonneg N
    have := logCoeff_nonneg hC hH
    positivity
  refine ⟨hjoint.1,hjoint.2,?_,?_⟩
  · intro z' hz'
    refine pair_estimate (ν := νi) (a := id) (a' := fun _ => z') (w := fun _ => 1)
      hΨ htT hwin' hb hbsmall hp' hbump hχ.continuous hφ.1.continuous hC hM hH hpt hint hK₁ hB
      (absorb_fixed N hD3 hD1) measurable_id measurable_const measurable_const
      (hi.mono fun _ hz => ⟨hz,hz'⟩) (fun z hz hz'' => (hdom z z' hz hz'').2) ?_
    intro Λ hΛ u hu v hv
    simp only [mul_one,id_eq]
    exact (he13 Λ hΛ u hu v hv).1 z' hz'
  · intro z hz
    refine pair_estimate (ν := νj) (a := fun _ => z) (a' := id) (w := fun _ => 1)
      hΨ htT hwin' hb hbsmall hp' hbump hχ.continuous hφ.1.continuous hC hM hH hpt hint hK₂ hB
      (absorb_fixed N hD3 hD2) measurable_const measurable_id measurable_const
      (hj.mono fun _ hz' => ⟨hz,hz'⟩) (fun z' hz'' hz' => (hdom z z' hz'' hz').2) ?_
    intro Λ hΛ u hu v hv
    simp only [mul_one,id_eq]
    exact he2 Λ hΛ u hu v hv z hz


open Classical in
theorem exact_dyad_est (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) (hT0 : 0 ≤ T) :
    (∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ) ∧
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ) ∧
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      -- D-E1 (v2.2, R-4): the Bochner integrals and derivatives inside the defs are genuine
      (∀ l : Fin N, ∀ t' ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
        Integrable (fun y : Phase d => rieszForce s (x - y.1)) (densMeas (compDens f₀ Ψ l t')) ∧
        (∀ k : ℕ, Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1)
          (densMeas (compDens f₀ Ψ l t'))) ∧
        ∀ z : Phase d, 0 < compDens f₀ Ψ l t' z →
          DifferentiableAt ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ l t' (z.1, v))) z.2) ∧
      (∀ x x' : Pos d, 0 < gridDist q hq x x' →
        IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
          (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))) ∧
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        -- D-E1 (v2.2, R-4), at this pair, time and scale
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k)) ∧
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) ∧
        -- eq:avg
        eLpNorm (fun p : Phase d × Phase d =>
            avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) +
          eLpNorm (fun p : Phase d × Phase d =>
            gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
        eLpNorm (fun p : Phase d × Phase d =>
            avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) ∧
        -- eq:linfty
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z'| ≤
            C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
          ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) ∧
        -- eq:same
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) ∧
        -- eq:avg with one argument fixed, at cost C_n
        (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
          eLpNorm (fun z => avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) +
            eLpNorm (fun z => gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z => avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          eLpNorm (fun z' => avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) +
            eLpNorm (fun z' => gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z' => avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log N) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) := by
  refine ⟨KineticRiesz.Impl.LaneA.LemEst.lemEst_C1 hd hs0 hs hq hbump T hT, ?_⟩
  intro Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  have hd1 : 1 ≤ d := by omega
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨N8, h8N⟩ := exists_exact_compFlow hd hs0 hs hq0 hβ hrate hbump hTst (hT0.trans hTT.le) hζ
  obtain ⟨N10e, h10eN⟩ := exact_le10e d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨Hf, bf, hbf, h10fH⟩ := exact_le10f d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨Hg, bg, hbg, h10gH⟩ := exact_le10g d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H18, b18, hb18, h18H⟩ := exact_le18 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H19, b19, hb19, h19H⟩ := exact_le19 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H20, b20, hb20, h20H⟩ := exact_le20 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  have hw : 0 < (Tst - T) ^ 2 := pow_pos (by linarith) 2
  refine ⟨max Hf (max Hg (max H18 (max H19 H20))), min bf (min bg (min b18 (min b19 (min b20 ((Tst - T) ^ 2))))),
    lt_min hbf (lt_min hbg (lt_min hb18 (lt_min hb19 (lt_min hb20 hw)))), ?_⟩
  intro H hH bst hbst hb φ φfar hφ
  simp only [max_le_iff] at hH
  simp only [le_min_iff] at hb
  obtain ⟨hHf, hHg, hH18, hH19, hH20⟩ := hH
  obtain ⟨hbf', hbg', hb18', hb19', hb20', hbw⟩ := hb
  obtain ⟨Nf, hfN⟩ := h10fH H hHf bst hbst hbf' φ φfar hφ
  obtain ⟨Ng, hgN⟩ := h10gH H hHg bst hbst hbg' φ φfar hφ
  obtain ⟨C18, N18, h18N⟩ := h18H H hH18 bst hbst hb18' φ φfar hφ
  obtain ⟨C19, N19, h19N⟩ := h19H H hH19 bst hbst hb19' φ φfar hφ
  obtain ⟨C20, N20, h20N⟩ := h20H H hH20 bst hbst hb20' φ φfar hφ
  refine ⟨max 0 (max C18 (max C19 C20)), max N8 (max N10e (max Nf (max Ng (max N18 (max N19 N20))))),
    fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN8, hN10e, hNf, hNg, hN18, hN19, hN20⟩ := hN
  have hC0 : (0 : ℝ) ≤ max 0 (max C18 (max C19 C20)) := le_max_left _ _
  have hC18 : C18 ≤ max 0 (max C18 (max C19 C20)) := le_max_of_le_right (le_max_left _ _)
  have hC19 : C19 ≤ max 0 (max C18 (max C19 C20)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC20 : C20 ≤ max 0 (max C18 (max C19 C20)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨h8N N hN8, fun Ψ hΨ => ?_⟩
  obtain ⟨B, Rr, hreg⟩ := hΨ.regular
  refine ⟨fun l t' ht' x => ?_, fun x x' hg => KineticRiesz.Impl.LaneJ.LemEst.Tor10d.lemEst_10d s q hq x x' hg,
    fun i j hij t ht k => ?_⟩
  · obtain ⟨hc2, -, hsupp⟩ := hreg l t' ht'
    exact ⟨KineticRiesz.Impl.LaneJ.LemEst.Tor10a.lemEst_10a hd1 s hsd _ hc2.continuous Rr hsupp x,
      fun k => KineticRiesz.Impl.LaneJ.LemEst.Tor10b.lemEst_10b s hs0 q hq bst hbst φ φfar hφ k _ hc2.continuous
        Rr hsupp x,
      fun z hz => KineticRiesz.Impl.LaneJ.LemEst.TenC.lemEst_10c _ hc2 z hz⟩
  · have hk : bst / 2 ^ k ≤ (Tst - T) ^ 2 :=
      (div_le_self hbst.le (one_le_pow₀ one_le_two)).trans hbw
    have hwin : Real.sqrt (bst / 2 ^ k) ≤ Tst - T := by
      have := Real.sqrt_le_sqrt hk
      rwa [Real.sqrt_sq (by linarith)] at this
    have hx : ∀ e : ℝ, 0 ≤ (bst / 2 ^ k) ^ e := fun e => Real.rpow_nonneg (by positivity) e
    have hL : 1 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
    obtain ⟨a1, a2, a3, a4⟩ := h18N N hN18 Ψ hΨ i j hij t ht k hwin
    have l19 := h19N N hN19 Ψ hΨ i j hij t ht k hwin
    have s20 := h20N N hN20 Ψ hΨ i j hij t ht k
    refine ⟨fun z z' hz hz' => ⟨hfN N hNf Ψ hΨ i j hij t ht k z z' hz hz', hgN N hNg Ψ hΨ i j hij t ht k z z' hz hz'⟩,
      h10eN N hN10e Ψ hΨ i j hij t ht, a1.trans (ofReal_mono_C hC18 (hx _)), a2.trans (ofReal_mono_C hC18 (hx _)),
      fun z z' hz hz' => ⟨(l19 z z' hz hz').1.trans (log_mono_C hC19 hC0 hL (hx _)),
        (l19 z z' hz hz').2.trans (log_mono_C hC19 hC0 hL (hx _))⟩,
      s20.trans (ofReal_mono_C hC20 (hx _)),
      fun z' hz' => ⟨(a3 z' hz').1.trans (ofReal_log_mono_C hC18 hC0 hL (hx _)),
        (a3 z' hz').2.trans (ofReal_log_mono_C hC18 hC0 hL (hx _))⟩,
      fun z hz => ⟨(a4 z hz).1.trans (ofReal_log_mono_C hC18 hC0 hL (hx _)),
        (a4 z hz).2.trans (ofReal_log_mono_C hC18 hC0 hL (hx _))⟩⟩

end KineticRiesz.Pro.EqualGrid
