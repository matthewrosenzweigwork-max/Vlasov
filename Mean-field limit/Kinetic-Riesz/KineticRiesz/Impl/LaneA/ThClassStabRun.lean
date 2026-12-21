module

public import KineticRiesz.Impl.LaneA.ThClassStabFixed

/-!
# th:class TC-19 layer 6c-3 (author A): existence and stability at one `N` (source l.4823-4865)

`tc19_fixed`: with eq:forcebound available at every time of `[0,T]` (`hFB`, already with `ε_n² ≤ ε²`), eq:noise,
and the numeric choices of PRD-58 as explicit inequalities, the eq:ode solution from the array exists on `[0,T]`
(continuation inside the compact separation set, `exists_fwd_of_apriori`) and every solution satisfies the three
TC-19 bounds. A conditional helper: it is applied in `tc19_stability` with every hypothesis discharged.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClassWithinGrid
  KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.ODECont

variable {d q : ℕ}

theorem tc19_fixed (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (hS : ∀ i l, 0 < sd i l)
    (s : ℝ) (N : ℕ) (exc : Finset (Fin ng)) (Ξ : ℝ → Fin ng → Phase d) (Λ : ℝ → ℝ)
    (yw : ((i : Fin ng) → GridIdx (sd i) → Pos d) × ((i : Fin ng) → GridIdx (sd i) → Pos d))
    {T nR ε C C₀ η thr A0b L E2 nA δ Cd θ : ℝ} (hT : 0 ≤ T)
    (hΞ : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, accR s hq N sd exc (fun j => (Ξ t j).1) i) (Icc 0 T) t)
    (hrad : ∀ t ∈ Icc (0 : ℝ) T, ∀ i l, δ ≤ planeRadius q hq l (Ξ t i).1)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → nA < gridDist q hq (Ξ t i).1 (Ξ t j).1)
    (hΛc : ContinuousOn Λ (Icc 0 T)) (hΛ0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Λ t)
    (hL : ∫ t in (0 : ℝ)..T, Λ t ≤ L)
    (hFB : ∀ t ∈ Icc (0 : ℝ) T, ∀ (y : (i : Fin ng) → GridIdx (sd i) → Pos d) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
      ∑ i, anorm ρ 1 (y i) ≤ thr →
      ∑ i, anorm ρ 0 (wdotA s hq N sd exc (fun j => (Ξ t j).1) y i) ≤
        C * Λ t * ∑ i, anorm ρ 0 (y i) + C * ε ^ 2 * ∑ i, anorm ρ 2 (y i) + η)
    (hN : NoiseOK θ yw.1 yw.2)
    (hnR : 1 ≤ nR) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀) (hη : 0 ≤ η)
    (hρT : C₀ * ε * T ≤ 1) (hA0b : 3 * nR * ng * Real.exp (-(ng : ℝ) ^ θ) ≤ A0b)
    (hB : (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) < ε * thr)
    (hBE : (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) ≤ E2)
    (hE4 : 4 * E2 ≤ nA) (hnA : 0 < nA) (hδ : 0 < δ) (hCd0 : 0 ≤ Cd)
    (hCd : ∀ (S : Fin q → ℕ), (∀ l, 0 < S l) → ∀ (α γ : GridIdx S) (ρ : ℝ), 0 ≤ ρ →
      ∀ (y : GridIdx S → Pos d) (X : Pos d) (δ : ℝ), 0 < δ → (∀ l, δ ≤ planeRadius q hq l X) →
        2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ -
            Cd * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ * anorm ρ 1 y ≤
          ‖planeRotation q hq (gridAngle γ) (X + y γ) -
            planeRotation q hq (gridAngle (γ + α)) (X + y (γ + α))‖)
    (hCdthr : Cd * thr ≤ δ / Real.pi) :
    (∃ Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d, Zc 0 = arrayMap hq (Ξ 0, yw) ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Zc (arrField s N (Zc t)) (Icc 0 T) t) ∧
    ∀ Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d, (Zc 0 = arrayMap hq (Ξ 0, yw) ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Zc (arrField s N (Zc t)) (Icc 0 T) t) →
      ∀ t ∈ Icc (0 : ℝ) T,
      (∀ b : Σ i, GridIdx (sd i), ‖Zc t b - phaseRotation q hq (gridAngle b.2) (Ξ t b.1)‖ ≤ E2) ∧
      (∀ b b' : Σ i, GridIdx (sd i), b.1 ≠ b'.1 →
        gridDist q hq (Ξ t b.1).1 (Ξ t b'.1).1 / 2 ≤ ‖(Zc t b).1 - (Zc t b').1‖) ∧
      (∀ (i : Fin ng) (γ α : GridIdx (sd i)), (∃ l, (α l).val ≠ 0) →
        δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (sd i l : ℝ)‖ ≤
          ‖(Zc t ⟨i, γ⟩).1 - (Zc t ⟨i, γ + α⟩).1‖) := by
  have hC₀ε : 0 ≤ C₀ * ε := mul_nonneg (by linarith) hε.le
  have hρ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ 1 - C₀ * ε * t := fun t ht => by
    have : C₀ * ε * t ≤ C₀ * ε * T := mul_le_mul_of_nonneg_left ht.2 hC₀ε
    linarith
  have hnR0 : 0 < nR := by linarith
  have hεR : ε ≤ nR := hε1.trans hnR
  have hsol : ∀ (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (b : ℝ), 0 ≤ b → b ≤ T →
      Zc 0 = arrayMap hq (Ξ 0, yw) →
      (∀ t ∈ Icc (0 : ℝ) b, HasDerivWithinAt Zc (arrField s N (Zc t)) (Icc 0 b) t) →
      ∀ t ∈ Icc (0 : ℝ) b, stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) t ≤
        (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) := by
    intro Zc b hb0 hbT h0 hZ
    exact apriori_sol hq s N exc Ξ Zc Λ hT hb0 hbT hΞ hZ hnR0 hε hεR hC hC₀1 hCC₀ hη hρ hΛc hΛ0 hFB
      ((stabA_zero_le hq Zc Ξ yw h0 hN hnR hε1).trans hA0b) hL hB
  obtain ⟨RΞ, hRΞ⟩ : ∃ R, ∀ t ∈ Icc (0 : ℝ) T, ‖Ξ t‖ ≤ R :=
    isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun i t ht => (hΞ i t ht).continuousWithinAt)
  have hκ0 : 0 < min (nA / 2) (2 * δ / (1 + ∑ i, ∑ l, (sd i l : ℝ))) :=
    lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hmem : ∀ (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      stabA nR ε C₀ (yA hq Zc Ξ) (wA hq Zc Ξ) t ≤
        (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) →
      Zc t ∈ sepSet (Σ i, GridIdx (sd i)) d (min (nA / 2) (2 * δ / (1 + ∑ i, ∑ l, (sd i l : ℝ))))
        (RΞ + E2) := by
    intro Zc t ht hA
    obtain ⟨p1, p2, p3⟩ := pointwise_of_small hq hS Zc Ξ t hnR hε (hρ t ht) hA hBE hB.le hE4 (hsep t ht) hδ
      (hrad t ht) hCd0 hCd hCdthr
    exact mem_sepSet_of hq hS (Zc t) (Ξ t) hδ p1 p2 (fun i γ α _ => p3 i γ α) (hsep t ht)
      (fun i => (norm_le_pi_norm (Ξ t) i).trans (hRΞ t ht))
  refine ⟨?_, fun Zc hZc t ht => ?_⟩
  · have hL0 : 0 ≤ L := (intervalIntegral.integral_nonneg (μ := volume) hT fun t ht => hΛ0 t ht).trans hL
    have hA0b0 : 0 ≤ A0b :=
      le_trans (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Real.exp_pos _).le) hA0b
    have hA0Bx : A0b ≤ (A0b + η * T) * Real.exp (T * (nR + C₀ * ε) + C * nR⁻¹ * L) := by
      have h1 : 0 ≤ T * (nR + C₀ * ε) := mul_nonneg hT (by linarith)
      have h2 : 0 ≤ C * nR⁻¹ * L := mul_nonneg (mul_nonneg hC (inv_nonneg.2 hnR0.le)) hL0
      have h3 := Real.one_le_exp (add_nonneg h1 h2)
      have h4 := mul_nonneg hη hT
      nlinarith
    have hx₀ : arrayMap hq (Ξ 0, yw) ∈ noColl (Σ i, GridIdx (sd i)) d := by
      refine sepSet_subset _ (RΞ + E2) hκ0
        (hmem (fun _ => arrayMap hq (Ξ 0, yw)) 0 ⟨le_rfl, hT⟩ ?_)
      exact ((stabA_zero_le hq _ Ξ yw rfl hN hnR hε1).trans hA0b).trans hA0Bx
    have hbd : ∀ (γ : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (b : ℝ), 0 ≤ b → b ≤ T →
        γ 0 = arrayMap hq (Ξ 0, yw) →
        IsSolOn (arrField s N) (noColl (Σ i, GridIdx (sd i)) d) γ 0 b → ∀ t ∈ Icc (0 : ℝ) b,
        γ t ∈ sepSet (Σ i, GridIdx (sd i)) d (min (nA / 2) (2 * δ / (1 + ∑ i, ∑ l, (sd i l : ℝ))))
          (RΞ + E2) := by
      intro γ b hb0 hbT hγ0 hγ t ht
      exact hmem γ t ⟨ht.1, ht.2.trans hbT⟩ (hsol γ b hb0 hbT hγ0 (fun t ht => (hγ t ht).2) t ht)
    obtain ⟨γ, hγ0, hγ⟩ := exists_fwd_of_apriori (isOpen_noColl (ι := Σ i, GridIdx (sd i)) (d := d))
      (contDiffOn_arrField s N) hx₀ hT (isCompact_sepSet _ (RΞ + E2)) (sepSet_subset _ (RΞ + E2) hκ0) hbd
    exact ⟨γ, hγ0, fun t ht => (hγ t ht).2⟩
  · obtain ⟨h0, hZ⟩ := hZc
    obtain ⟨p1, p2, p3⟩ := pointwise_of_small hq hS Zc Ξ t hnR hε (hρ t ht) (hsol Zc T hT le_rfl h0 hZ t ht)
      hBE hB.le hE4 (hsep t ht) hδ (hrad t ht) hCd0 hCd hCdthr
    exact ⟨p1, p2, fun i γ α _ => p3 i γ α⟩

end KineticRiesz.Impl.LaneA.ThClassStab
