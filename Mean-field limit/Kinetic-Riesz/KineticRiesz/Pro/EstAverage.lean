module

public import KineticRiesz.Pro.EstAvgGeneral
public import KineticRiesz.Pro.EstMoments
public import KineticRiesz.Impl.LaneA.LemEstAssembly

/-! LE-18 (averaging) for lem:est, manuscript lines 4135–4200.
All radii are chosen before H, the dyadic partition and the constant M.
The constants from the moment estimates are chosen after M and before N. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Impl.LaneA.LemEstAssembly

theorem absorb_fixed {D C H p K : ℝ} (n : ℕ) (h3 : 3 ≤ D)
    (hD : 2 * logCoeff C H * kerFactor p K ≤ D) :
    2 * (logCoeff C H * (1 + Real.log n)^3) * kerFactor p K ≤
      D * (1 + Real.log n)^D := by
  rw [← mul_assoc, mul_right_comm _ ((1 + Real.log n)^3)]
  exact logAbsorb h3 hD (Real.log_natCast_nonneg n)

theorem le18 : Le18Stmt := by
  intro d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Hk, bk, hbk, hk⟩ :=
    compFlow_kernel_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Ht, bt, hbt, htime⟩ :=
    le10f d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨b₁, hb₁, h13⟩ :=
    compFlow_e13 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨b₂, hb₂, h2⟩ :=
    compFlow_e2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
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
  have hpt : PointBounds s hq f₀ h χ H φ N (side N) Ψ b i j t C M :=
    hKer N hNk Ψ hΨ i j hij t ht b hb hbst'
  have hint : TimeInt s hq f₀ h χ H φ N (side N) Ψ b i j t :=
    hInt N hNt Ψ hΨ i j hij t ht k
  have he13 := hm13 N hN₁ Ψ hΨ i j t ht b hb (hbst'.trans hb1')
  have he2 := hm2 N hN₂ Ψ hΨ i j t ht b hb (hbst'.trans hb2')

  have hdom := fun z z' => @dominate d q (nG N) N hq s c H t b f₀ h χ φ (side N) Ψ i j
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
  have hB : 0 ≤ logCoeff C H * (1 + Real.log (nG N)) ^ 3 := by
    have := Real.log_natCast_nonneg (nG N)
    have := logCoeff_nonneg hC hH
    positivity
  refine ⟨hjoint.1,hjoint.2,?_,?_⟩
  · intro z' hz'
    refine pair_estimate (ν := νi) (a := id) (a' := fun _ => z') (w := fun _ => 1)
      hΨ htT hwin' hb hbsmall hp' hbump hχ.continuous hφ.1.continuous hC hM hH hpt hint hK₁ hB
      (absorb_fixed (nG N) hD3 hD1) measurable_id measurable_const measurable_const
      (hi.mono fun _ hz => ⟨hz,hz'⟩) (fun z hz hz'' => (hdom z z' hz hz'').2) ?_
    intro Λ hΛ u hu v hv
    simp only [mul_one,id_eq]
    exact (he13 Λ hΛ u hu v hv).1 z' hz'
  · intro z hz
    refine pair_estimate (ν := νj) (a := fun _ => z) (a' := id) (w := fun _ => 1)
      hΨ htT hwin' hb hbsmall hp' hbump hχ.continuous hφ.1.continuous hC hM hH hpt hint hK₂ hB
      (absorb_fixed (nG N) hD3 hD2) measurable_const measurable_id measurable_const
      (hj.mono fun _ hz' => ⟨hz,hz'⟩) (fun z' hz'' hz' => (hdom z z' hz'' hz').2) ?_
    intro Λ hΛ u hu v hv
    simp only [mul_one,id_eq]
    exact he2 Λ hΛ u hu v hv z hz

#print axioms le18

end KineticRiesz.Pro.Est
