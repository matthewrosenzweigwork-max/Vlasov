module
public import KineticRiesz.Pro.ClassGradBounds
public import KineticRiesz.Pro.ClassTwoSided
public import KineticRiesz.Pro.ClassGradientSum
public import KineticRiesz.Pro.ClassSurvival
/-! Estimate for distinct labels, after removing their two-label projection,
for the full centered angular force, uniformly in the finite set of scales. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Pro.Est Triple
theorem comparison_contractions (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (ht0 : 0 ≤ T) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧ ∀ᶠ N in atTop,
    (∃ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
    ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
    ∀ t ∈ Icc (0 : ℝ) T,
    let m := fun i => densMeas (compDens f₀ Ψ i t)
    let K := fun j => centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t
    let L := fun (k : ℕ) i j => mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
      (gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t)
    let a := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
    let p := 1/4 - orbitExcess d q s
    let U := fun k => symAverage (contracted m K (L k))
    (∀ i, IsProbabilityMeasure (m i)) ∧
    DyadData m U bst p a D ∧
    ∀ k, Measurable (scalarTriple K (L k)) ∧
      eLpNorm (fun x => scalarTriple K (L k) x - pairStat (U k) x) 1 (Measure.pi m) ≤
        ENNReal.ofReal (C * (bst/2^k)^p * (nG N:ℝ)^((-1:ℝ)/8)) := by
  obtain ⟨H₀,b₀,hb₀,hg⟩ := gradient_bounds d q s hd hs0 hs hq hp horb hextra
    β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Kx,δ,V,M,N₀,hKx,hδ,hkr,hB⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hs hbump hTst
    (ht0.trans hTT.le) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨W,N₁,hw⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨C,hC,hforce⟩ := single_force hs0 hq hp horb Kx hKx δ hδ V |M| W (abs_nonneg _)
  refine ⟨H₀,b₀,hb₀,?_⟩
  intro H hH bst hbst hbb φ φfar hφ
  obtain ⟨D,hD,hdata⟩ := hg H hH bst hbst hbb φ φfar hφ
  obtain ⟨J,hJ,hschur⟩ := force_schur hs0 hq hp horb Kx hKx δ hδ V |M| W (abs_nonneg _)
  let C' := 432 * ((ENNReal.ofReal C)^((5:ℝ)/8)).toReal * D
  let D' := max D (2 * J.toReal * D)
  have hDD : D ≤ D' := le_max_left _ _
  have hJD : 2 * J.toReal * D ≤ D' := le_max_right _ _
  refine ⟨C',D',by unfold C'; positivity,hD.trans_le hDD,?_⟩
  filter_upwards [hdata,eventually_ge_atTop N₀,eventually_ge_atTop N₁] with N hN hN₀ hN₁
  refine ⟨hN.1,?_⟩
  intro Ψ hΨ t ht m K L a p U
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have hdata' := hN.2 Ψ hΨ t ht
  have hprob (j) : IsProbabilityMeasure (m j) :=
    (LemEstFlowMP.compFlow_measurePreserving (by omega : 1 ≤ d) hs0 (by linarith : s+1 < d)
      hbump hζ hΨ j t ht').2.2
  have hker (j) := centered_data f₀ N (side N) Ψ t j (angAvgForce s q hq)
    (measurable_angAvgForce_joint s q hq)
  let n := nG N
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hh (k) := hB N hN₀ Ψ hΨ k t ht'
  have hM (i) (y) := ((hh i).2 y).trans (le_abs_self _)
  have hV (i) (y) (hy : compDens f₀ Ψ i t y ≠ 0) := (norm_snd_le y).trans ((hh i).1 y hy).2
  have hgr (i) (y) (hy : compDens f₀ Ψ i t y ≠ 0) :=
    And.intro ((hh i).1 y hy).1 (hkr _ ((hh i).1 y hy).1).2
  have hf (i) := (hreg i t ht').1.continuous.measurable
  have hae (i) := ae_compDens_pos hΨ ht' i
  have hK' (i j) (hij : i ≠ j) : ForceBounds (m i) (m j) (K j) J (ENNReal.ofReal C) := by
    obtain ⟨hr,hc⟩ := hschur _ _ (hf i) (hf j) (hprob i) (hprob j) (hM i) (hM j) (hV i) (hV j)
      (hgr i) (hgr j) (hae i) (hae j) ((n:ℝ) * gridWeight N (side N) j) (by unfold gridWeight; positivity) (hw N hN₁ j)
    refine ⟨(hker j).1,(hdata' i j hij).1.mono (fun x hx => (hker j).2 x hx),?_,hr,hc⟩
    filter_upwards [hae i] with x hx
    exact hforce n N (side N) f₀ Ψ t j x (hf j) (hprob j) (hM j) (hV j) (hgr j) (hw N hN₁ j)
      (hgr i x hx.ne').1 (hgr i x hx.ne').2
  have hlog : 1 ≤ (1:ℝ)+Real.log n := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hlog0 : 0 < 1+Real.log n := zero_lt_one.trans_le hlog
  have hq' (k : ℕ) := one_dyad m K (L k) hJ ENNReal.ofReal_ne_top
    (show 0 ≤ D*(bst/2^k)^p by positivity)
    (show 0 ≤ D*(1+Real.log n)^D*(bst/2^k)^p by positivity)
    (show 0 ≤ D*(1+Real.log n)^D*(bst/2^k)^(-a) by positivity)
    (fun j => (hker j).1) hK' (fun i j hij => (hdata' i j hij).2 k)
  refine ⟨hprob,?_,?_⟩
  · intro k
    have hD' : 0 < D' := hD.trans_le hDD
    have hle := mul_le_mul hJD (Real.rpow_le_rpow_of_exponent_le hlog hDD)
      (Real.rpow_nonneg hlog0.le _) hD'.le
    refine (hq' k).1.mono ?_ ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hJD (by positivity)
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  · intro k
    unfold C'
    rw [mul_assoc (432 * _) D]
    exact (hq' k).2

#print axioms comparison_contractions
end KineticRiesz.Pro.Class
