module
public import KineticRiesz.Pro.ClassErrPoint

/-! Combine the four residual errors at one time. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneT.LemEst
variable {A A' A'' t bst : ℝ} {spec exc : Finset (Fin n)} {S : Finset ℕ} {ψ : ℝ → ℝ}

theorem comparison_error_at {Do Dd Ds Lo Ld ξo ξd ξs ε : ℝ}
    (hp : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (ho : 0 < Do) (hd : 0 < Dd) (hs : 0 < Ds) (hlo : 0 < Lo) (hld : 0 < Ld)
    (hn : 1 ≤ (n:ℝ))
    (hbudget : (n:ℝ)^((1:ℝ)/2) + (n:ℝ)^(1-ε) ≤ (n:ℝ)^(1-min (1/2) ε / 2))
    (hO :
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    let W := fun i j => pairKernel s hq f₀ h χ H ψ N side Ψ 1 i j t
    PairData μ W Do (Lo * (1+Real.log n)^Lo) ((n:ℝ)^((1:ℝ)/2)) ∧
    ∃ E : Config d n → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi μ) ≤ ENNReal.ofReal ((n:ℝ)^(-ξo)) ∧
      ∀ x ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t,
      let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
      let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t (x i) (x j)
      let Dv := fun i => accR s hq N side exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (x i).1
      let b := fun i => bias s f₀ N side Ψ t i (x i).1
      let K := fun i j => centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t (x i) (x j)
      |ordered (fun i j => As i (omittedK s hq f₀ N side Ψ t bst φ ψ S j (x i) (x j)))| ≤ E x ∧
      |∑ i, As i (quadErr Dv b K i)| ≤ 1 ∧
      |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1)
    (hD :
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    ∃ W : Fin n → Fin n → Phase d → Phase d → ℝ,
    PairData μ W Dd (Ld * (1+Real.log n)^Ld) ((n:ℝ)^(1-ε)) ∧
    ∃ E : Config d n → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (Dd * (n:ℝ)^(-ξd)) ∧
      ∀ x, |triple (fun i j l =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ l t)
          (gradL s hq f₀ h χ H φ N side Ψ (bst/2^k) i l t) (x i) (x l))
          (centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t (x i) (x j))) - ustatNonident W (fun i x => x i) x| ≤ E x)
    (hS :
    ∃ E : Config d n → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (Ds * (n:ℝ)^(-ξs)) ∧
      ∀ x, |diagonal (fun i j =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
          (gradL s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t) (x i) (x j))
          (centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t (x i) (x j)))| ≤ Ds + E x)
    (hB :
      let E := biasCost s hq f₀ h χ H φ N side Ψ bst S t
      Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        ∫⁻ z, ENNReal.ofReal (E z) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal ((n:ℝ)^((-1:ℝ)/4))) :
    ComparisonError (fun i => densMeas (compDens f₀ Ψ i t))
      (comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t)
      (residualMagnitude s hq f₀ h χ H φ N side Ψ bst ζ exc S t)
      S (repAvgV s hq f₀ h χ H φ N side Ψ bst t)
      (Do + ((1+Dd)+(Ds+1))) (Lo+Ld) (min (1/2) ε / 2)
      (min ξo (min ξd (min ξs (1/4)))) := by
  let ξ := min ξo (min ξd (min ξs (1/4)))
  let μ := fun i => densMeas (compDens f₀ Ψ i t)
  let W := fun i j => pairKernel s hq f₀ h χ H ψ N side Ψ 1 i j t
  let B := biasCost s hq f₀ h χ H φ N side Ψ bst S t
  obtain ⟨hW,E,hEm,hE0,hE1,hE⟩ := hO
  obtain ⟨P,hP,F,hFm,hF0,hF1,hF⟩ := hD
  obtain ⟨G,hGm,hG0,hG1,hG⟩ := hS
  obtain ⟨hBm,hB0,hB1⟩ := hB
  have hξo : ξ ≤ ξo := min_le_left _ _
  have hξd : ξ ≤ ξd := (min_le_right _ _).trans (min_le_left _ _)
  have hξs : ξ ≤ ξs := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξb : ξ ≤ 1/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE' : (∫⁻ z, ENNReal.ofReal (E z) ∂Measure.pi μ) ≤ ENNReal.ofReal (1 * (n:ℝ)^(-ξo)) := by
    rw [one_mul]; exact hE1
  have hB' : (∫⁻ z, ENNReal.ofReal (B z) ∂Measure.pi μ) ≤ ENNReal.ofReal (1 * (n:ℝ)^(-(1/4:ℝ))) := by
    rw [one_mul,←neg_div]; exact hB1
  have hEF := small_join hEm hE0 hF0 zero_le_one hd.le
    (small_relax hn zero_le_one hξo hE') (small_relax hn hd.le hξd hF1)
  have hGB := small_join hGm hG0 hB0 hs.le zero_le_one
    (small_relax hn hs.le hξs hG1) (small_relax hn zero_le_one hξb hB')
  have hEF0 (x) := add_nonneg (hE0 x) (hF0 x)
  have hGB0 (x) := add_nonneg (hG0 x) (hB0 x)
  have hsum := small_join (hEm.add hFm) hEF0 hGB0 (by positivity) (by positivity) hEF hGB
  refine ⟨fun i j z y => W i j z y + P i j z y, fun x => (E x+F x)+(G x+B x),
    joint_pair hW hP ho hd hlo hld (by linarith) hbudget,
    (hEm.add hFm).add (hGm.add hBm),fun x => add_nonneg (hEF0 x) (hGB0 x),
    hsum.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),
    fun x hx => ?_⟩
  obtain ⟨he,he1,he2⟩ := hE x hx
  exact residual_point (ψ := ψ) (ζ := ζ) (exc := exc) (S := S) (φ := φ)
    x hx.2.1 P (by linarith) (hF x) (hG x) he he1 he2

#print axioms comparison_error_at
