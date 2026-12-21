module

public import KineticRiesz.Impl.LaneE.X5dStab
public import KineticRiesz.Impl.LaneE.X5dSuperDer

/-!
# th:main approximation chain, X5d.8 (Lipschitz part): smallness of `Lip(E - E')` above Coulomb

"First take `i, j → ∞`, then `r ↓ 0`" (source l.9327-9328), in the PRD-51 form: eq:superder at unit scale
plus the eq:super/Gronwall displacement bound `D ≤ C δ^{1-(s+1)/d}` (X5d.8). For every `ε > 0` there is
`δ₀ > 0`, depending only on `f₀, g, T, R, L, M` and the slab-Lipschitz bound `ΛF` of the second datum,
such that `δ ≤ δ₀` forces the difference of the two fields to be `ε`-Lipschitz at unit scale on `[0, T]`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A function continuous at `0` and vanishing there is small on some `[0, a]`. -/
theorem exists_pos_le_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : f 0 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → x ≤ a → f x ≤ ε := by
  obtain ⟨η, hη, H⟩ := Metric.continuousAt_iff.1 hf ε hε
  refine ⟨η / 2, by positivity, fun x hx0 hxa => ?_⟩
  have hx : dist x 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith
  have := H hx
  rw [Real.dist_eq, h0, sub_zero] at this
  exact (le_abs_self _).trans this.le

/-- X5d.8, Lipschitz part (above Coulomb). -/
theorem x5d_lip_small (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) (ΛF : ℝ≥0∞) (hΛF : ΛF ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (F₀ z)) < ⊤ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') ≤ ΛF →
      IsRieszCharSol s f₀ T Φ → IsRieszCharSol s F₀ T Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖(rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x) -
        (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x' -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x')‖ ≤ ε * ‖x - x'‖ := by
  have hs1 : s + 1 < d := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨C₁, hC₁0, hsder⟩ := norm_rieszField_sub_lip_superder hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg
    T R L M ΛF hΛF
  obtain ⟨C₂, hC₂0, hst⟩ := x5d_stab_gt hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  set p := (d : ℝ) - (s + 1) with hpdef
  have hp : 0 < p := by rw [hpdef]; linarith
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  set e := (1 : ℝ) / (d + 1) with hedef
  have he : 0 < e := by rw [hedef]; positivity
  -- choice of `r`
  have hcr : ContinuousAt (fun r : ℝ => C₁ * innerC d s r) 0 := by
    unfold innerC
    exact continuousAt_const.mul (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).div_const _))
  have hcr0 : (fun r : ℝ => C₁ * innerC d s r) 0 = 0 := by
    simp only [innerC, ← hpdef, Real.zero_rpow hp.ne', zero_div, mul_zero]
  obtain ⟨r, hr, hrε⟩ := exists_pos_le_of_continuousAt hcr hcr0 (half_pos hε)
  have hrle := hrε r hr.le le_rfl
  set Kr := C₁ * (outerC d s r + 8 / r) with hKrdef
  -- choice of `δ₀`
  set φ : ℝ → ℝ := fun δ => Kr * (δ + δ ^ e + δ ^ β + (C₂ + 1) * δ ^ β) with hφdef
  have hcφ : ContinuousAt φ 0 := by
    have h1 := Real.continuousAt_rpow_const 0 e (Or.inr he.le)
    have h2 := Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
    exact continuousAt_const.mul (((continuousAt_id.add h1).add h2).add (continuousAt_const.mul h2))
  have hφ0 : φ 0 = 0 := by
    simp only [hφdef, Real.zero_rpow he.ne', Real.zero_rpow hβ.ne']; ring
  obtain ⟨δ₀, hδ₀, hδε⟩ := exists_pos_le_of_continuousAt hcφ hφ0 (half_pos hε)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hδδ₀ hfF t ht
    x x' hxx
  have hδβ : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
  set D := (C₂ + 1) * δ ^ β with hDdef
  have hD : 0 < D := by positivity
  have hdisp : ∀ z, ‖Φ t z - Φ' t z‖ ≤ D := fun z =>
    (hst F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hfF t ht z).trans
      (by rw [hDdef]; nlinarith)
  have hmain := hsder r hr F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip'
    t ht δ hδ hfF D hD hdisp x x' hxx
  have hφδ : φ δ ≤ ε / 2 := hδε δ hδ.le hδδ₀
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e1 : C₁ * (outerC d s r + 8 / r) * (δ + δ ^ e + δ ^ β + D) = φ δ := by
    simp only [hφdef, hKrdef, hDdef]
  rw [e1]
  linarith

end KineticRiesz.Impl.LaneE.X5d
