module

public import KineticRiesz.Impl.LaneH.GavgPacketE
public import KineticRiesz.Impl.LaneH.GavgPotLimit
public import KineticRiesz.Impl.LaneH.GavgBlockC

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), one branch of one sample
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `interactionPos_swap`: `H₊(f ∘ S) = H₊(f)` for the reflection `S` (an isometry);
* `measurable_interactionPos`: measurable dependence on the parameters;
* `pot_branch`: for one sample on the eq:ideal event and `u = ±A`,
  `|H₊(sol(uℓ)) - L^{-2} Σ_{i≠j} g_s(c_i - c_j)| ≤ γ(θ) U + σ(A, ε)` (l.7875-7903). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem measurable_interactionPos {X : Type*} [MeasurableSpace X] {F : X → Phase d → ℝ}
    (hF : Measurable (Function.uncurry F)) (s : ℝ) :
    Measurable fun x => interactionPos s (F x) := by
  have hρ := measurable_spatialDensityL hF
  unfold interactionPos
  exact Measurable.lintegral_prod_right' (f := fun r : X × (Pos d × Pos d) =>
    ENNReal.ofReal (rieszPotential s (r.2.1 - r.2.2)) * spatialDensityL (F r.1) r.2.1 *
      spatialDensityL (F r.1) r.2.2)
    ((((measurable_rieszPotential s).comp ((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd))).ennreal_ofReal.mul
      (hρ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (hρ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem interactionPos_swap (hd : 2 ≤ d) (s : ℝ) (f : Phase d → ℝ) :
    interactionPos s (fun z => f (swapPhase hd z)) = interactionPos s f := by
  have hS := swapFirstTwo_isometry hd
  have hSc : Continuous (swapFirstTwo hd) := hS.2.2.2
  let e : Pos d ≃ₜ Pos d :=
    { toFun := swapFirstTwo hd, invFun := swapFirstTwo hd, left_inv := hS.2.2.1,
      right_inv := hS.2.2.1, continuous_toFun := hSc, continuous_invFun := hSc }
  have hρ : ∀ x, spatialDensityL (fun z => f (swapPhase hd z)) x =
      spatialDensityL f (swapFirstTwo hd x) := fun x => by
    unfold spatialDensityL
    exact (swapFirstTwo_measurePreserving hd).lintegral_comp_emb e.measurableEmbedding
      (fun v => ENNReal.ofReal (f (swapFirstTwo hd x, v)))
  let e2 : Phase d ≃ₜ Phase d :=
    { toFun := swapPhase hd, invFun := swapPhase hd,
      left_inv := fun z => by simp only [swapPhase, hS.2.2.1],
      right_inv := fun z => by simp only [swapPhase, hS.2.2.1],
      continuous_toFun := (hSc.comp continuous_fst).prodMk (hSc.comp continuous_snd),
      continuous_invFun := (hSc.comp continuous_fst).prodMk (hSc.comp continuous_snd) }
  unfold interactionPos
  simp_rw [hρ]
  have hW : ∀ q : Pos d × Pos d, rieszPotential s (q.1 - q.2) =
      rieszPotential s ((swapPhase hd q).1 - (swapPhase hd q).2) := fun q => by
    show rieszPotential s (q.1 - q.2) =
      rieszPotential s (swapFirstTwo hd q.1 - swapFirstTwo hd q.2)
    rw [← hS.2.1]
    unfold rieszPotential
    rw [hS.1]
  refine Eq.trans ?_ ((swapPhase_measurePreserving hd).lintegral_comp_emb e2.measurableEmbedding
    (fun q => ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL f q.1 *
      spatialDensityL f q.2))
  refine lintegral_congr fun q => ?_
  show _ = ENNReal.ofReal (rieszPotential s ((swapPhase hd q).1 - (swapPhase hd q).2)) *
    spatialDensityL f (swapPhase hd q).1 * spatialDensityL f (swapPhase hd q).2
  rw [← hW q]
  rfl

theorem pot_branch (hd : 1 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0 : IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {C : ℝ} (hρ : ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    {L : ℕ} (hL : 1 ≤ L) {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : ℓ ^ (-s) = L) {u A : ℝ} (hu : |u| = A)
    {Ru r κ B θ ε : ℝ} (hRu : ∀ w ∈ tsupport (G u), ‖w‖ ≤ Ru) (hκ : A * r + Ru + 1 ≤ κ)
    (hB : 0 ≤ B) (hκB : κ * ℓ < 4 * B) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hθ : 2 * (κ * ℓ) ≤ θ * (8 * B))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {ϖ : Fin L → Pos d × Pos d} (hball : ∀ j, ‖(ϖ j).2‖ ≤ r)
    (hsep : ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) {S : Phase d → ℝ} (hSm : Measurable S)
    {comp : Fin L → Phase d → ℝ} (hsum : ∀ z, S z = (1 / (L : ℝ)) * ∑ j, comp j z)
    (hprob : ∀ j, IsProbDensity (comp j))
    (hclose : ∀ j (y v : Pos d),
      |ℓ ^ d * comp j (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)| ≤ ε)
    (hsupp : ∀ j (y v : Pos d), comp j (ℓ • y, v) ≠ 0 → ∃ w ∈ tsupport (G u),
      ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ ε) :
    |(interactionPos s S).toReal -
        ((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1)| ≤
      gammaS s θ * (((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1)) + selfSigma d s C A ε (Ru + 1) := by
  have hA0 : 0 ≤ A := hu ▸ abs_nonneg u
  have hloc : ∀ j z, comp j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ κ * ℓ := fun j z hz => by
    have := comp_loc (u := u) (ε := ε) hℓ hRu (hball j) (hsupp j) z hz
    refine this.trans ?_
    rw [mul_comm κ ℓ, hu]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    linarith
  have hceq := comp_eq_loc hL hsum ϖ hsep hκB hloc
  have hcm : ∀ j, Measurable (comp j) := fun j => by
    have : comp j = fun z => if ‖z.1 - (ϖ j).1‖ ≤ κ * ℓ then (L : ℝ) * S z else 0 :=
      funext (hceq j)
    rw [this]
    exact Measurable.ite (measurableSet_le (measurable_norm.comp (measurable_fst.sub_const _))
      measurable_const) (measurable_const.mul hSm) measurable_const
  have hF1 : ∀ j, ∫⁻ z, ENNReal.ofReal (comp j z) = 1 := fun j => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hprob j).2.1 (ae_of_all _ (hprob j).1),
      (hprob j).2.2, ENNReal.ofReal_one]
  have hS : S = fun z => (1 / (L : ℝ)) * ∑ j, comp j z := funext hsum
  rw [hS]
  exact ipos_sample hd hs.1 hL hcm (fun j => (hprob j).1) hF1 hθ0 hθ1 hsep hB hθ hloc
    (by
      have hC0 := packet_C_nonneg hρ
      have hN := KineticRiesz.LaneA.nearConst_nonneg (d := d) (s := s - 1) (by linarith [hs.2])
      unfold selfSigma
      have h1A : (0 : ℝ) ≤ 1 + A := by linarith
      refine mul_nonneg (one_div_nonneg.2 hs.1.le) (add_nonneg (mul_nonneg
        (add_nonneg (mul_nonneg hC0 (Real.rpow_nonneg h1A _)) (mul_nonneg hε0 ENNReal.toReal_nonneg))
        (mul_nonneg (Real.rpow_nonneg h1A _) hN))
        (mul_nonneg (Real.rpow_nonneg h1A _)
          (add_nonneg zero_le_one (mul_nonneg hε0 ENNReal.toReal_nonneg)))))
    (fun j x => self_bound_packet hd hs hG0 hG hρ hℓ hLℓ hu hRu hε0 hε1 (hcm j) (hprob j).1
      (hclose j) (hsupp j) x)

end KineticRiesz.Impl.LaneH
