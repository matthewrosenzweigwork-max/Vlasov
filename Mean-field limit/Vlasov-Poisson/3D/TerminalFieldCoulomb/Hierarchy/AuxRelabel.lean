import Mathlib
import TerminalFieldCoulomb.Hierarchy.NoisePermLaw
import TerminalFieldCoulomb.Hierarchy.ZetaAux
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet

/-!
# Relabelling invariance of the ζ-regularized auxiliary marginals (`cmp_marked_eq`,
"Symmetry among the omitted labels", the corresponding source passage)

* `relabel σ : PS N ≃L[ℝ] PS N`, `(x, v) ↦ (x ∘ σ, v ∘ σ)`; it preserves Lebesgue measure.
* `zetaAuxDrift_relabel`: the ζ-regularized auxiliary drift is relabelling-equivariant (the pair
  force, the prescribed field term and the clip term with its empirical field);
  `relabel_noiseVec`: the noise vectors are permuted.
* `acceptFactor_perm`: the acceptance factor of the prepared density is symmetric.
* `zetaAux_integral_relabel`: for a launch with a symmetric Lebesgue density `G₀`
  (`G₀ ∘ relabel σ = G₀`), the time marginals of the auxiliary process are relabelling invariant:
  `E h(relabel σ (Y_t)) = E h(Y_t)` for bounded measurable `h`.  This is derived from the
  independence of launch and noise, the i.i.d. Brownian coordinates and pathwise uniqueness
  (`integral_comp_equivariant`); it is not assumed.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prep

variable {N : ℕ}

/-- Relabelling as a linear equivalence: `(x, v) ↦ (x ∘ σ, v ∘ σ)`. -/
noncomputable def relabelLin (σ : Equiv.Perm (Fin N)) : PS N ≃ₗ[ℝ] PS N where
  toFun y := (fun i => y.1 (σ i), fun i => y.2 (σ i))
  invFun y := (fun i => y.1 (σ.symm i), fun i => y.2 (σ.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp

/-- Relabelling as a continuous linear equivalence. -/
noncomputable def relabel (σ : Equiv.Perm (Fin N)) : PS N ≃L[ℝ] PS N :=
  (relabelLin σ).toContinuousLinearEquiv

@[simp] theorem relabel_apply (σ : Equiv.Perm (Fin N)) (y : PS N) :
    relabel σ y = (fun i => y.1 (σ i), fun i => y.2 (σ i)) := rfl

theorem measurePreserving_relabel (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabel σ) volume volume := by
  have h := Recovery.measurePreserving_perm_pi (volume : Measure Space) σ
  have e : (relabel σ : PS N → PS N) =
      Prod.map (fun (x : Fin N → Space) i => x (σ i)) (fun (x : Fin N → Space) i => x (σ i)) := rfl
  rw [e]
  exact h.prod h

theorem zetaPairForce_perm (ψ : Space → ℝ) (ζ a : ℝ) (σ : Equiv.Perm (Fin N)) (x : Cfg N)
    (i : Fin N) : zetaPairForce ψ ζ a N (fun j => x (σ j)) i = zetaPairForce ψ ζ a N x (σ i) := by
  unfold zetaPairForce
  congr 1
  exact Finset.sum_equiv σ (by simp [Finset.mem_erase]) (fun j _ => rfl)

theorem empSmoothField_perm (ψ : Space → ℝ) (a : ℝ) (σ : Equiv.Perm (Fin N)) (x : Cfg N)
    (z : Space) : empSmoothField ψ a N (fun j => x (σ j)) z = empSmoothField ψ a N x z := by
  unfold empSmoothField
  congr 1
  exact Equiv.sum_comp σ fun j => kernelSmooth ψ a (z - x j)

theorem clipTerm_perm (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (s : ℝ) (σ : Equiv.Perm (Fin N)) (x : Cfg N) (i : Fin N) :
    clipTerm ψ ξ a b E N s (fun j => x (σ j)) i = clipTerm ψ ξ a b E N s x (σ i) := by
  unfold clipTerm
  rw [empSmoothField_perm]

theorem zetaAuxForce_perm (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (s : ℝ) (σ : Equiv.Perm (Fin N)) (x : Cfg N) (i : Fin N) :
    zetaAuxForce ψ ξ ζ a b E N s (fun j => x (σ j)) i = zetaAuxForce ψ ξ ζ a b E N s x (σ i) := by
  unfold zetaAuxForce
  rw [zetaPairForce_perm, clipTerm_perm]

/-- **Equivariance of the ζ-regularized auxiliary drift.** -/
theorem zetaAuxDrift_relabel (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (σ : Equiv.Perm (Fin N)) (s : ℝ) (y : PS N) :
    zetaAuxDrift ψ ξ ζ a b E N s (relabel σ y) = relabel σ (zetaAuxDrift ψ ξ ζ a b E N s y) := by
  simp only [zetaAuxDrift, relabel_apply]
  exact Prod.ext rfl (funext fun i => zetaAuxForce_perm ψ ξ ζ a b E s σ y.1 i)

/-- The noise vectors are permuted by relabelling. -/
theorem relabel_noiseVec (ν : ℝ) (σ : Equiv.Perm (Fin N)) (ik : Fin N × Fin 3) :
    relabel σ (noiseVec N ν ik) =
      noiseVec N ν (Equiv.prodCongr σ.symm (Equiv.refl (Fin 3)) ik) := by
  obtain ⟨i, k⟩ := ik
  simp only [relabel_apply, noiseVec, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  refine Prod.ext (funext fun _ => rfl) (funext fun j => ?_)
  by_cases h : σ j = i
  · subst h; simp
  · have h' : j ≠ σ.symm i := fun e => h (by rw [e, Equiv.apply_symm_apply])
    simp [h, h']

theorem tagPotential_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → Space) (i : Fin N) :
    tagPotential N (fun j => x (σ j)) i = tagPotential N x (σ i) := by
  unfold tagPotential
  congr 1
  exact Finset.sum_equiv σ (by simp [Finset.mem_erase]) (fun j _ => rfl)

/-- **The acceptance factor of the prepared density is symmetric.** -/
theorem acceptFactor_perm (χ η : ℝ → ℝ) (R : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → Space) :
    acceptFactor χ η R N (fun j => x (σ j)) = acceptFactor χ η R N x := by
  have hU : excessU η N (fun j => x (σ j)) = excessU η N x := by
    unfold excessU
    simp_rw [tagPotential_perm]
    exact Equiv.sum_comp σ fun i => η (tagPotential N x i)
  have hD : OffDiag (fun j => x (σ j)) ↔ OffDiag x := by
    constructor
    · intro h i j hij
      have := h (σ.symm i) (σ.symm j) (fun e => hij (σ.symm.injective e))
      simpa using this
    · intro h i j hij
      exact h (σ i) (σ j) (fun e => hij (σ.injective e))
  unfold acceptFactor
  classical
  rw [hU]
  exact if_congr hD rfl rfl

/-- A launch law with an `L`-invariant density relative to an `L`-invariant measure is
`L`-invariant. -/
theorem map_withDensity_of_invariant {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {L : E → E} (hL : MeasurePreserving L μ μ) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hgL : ∀ y, g (L y) = g y) : (μ.withDensity g).map L = μ.withDensity g := by
  ext S hS
  rw [Measure.map_apply hL.measurable hS, withDensity_apply _ (hL.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (hL.measurable hS),
    ← lintegral_indicator hS]
  have e : (S.indicator g) ∘ L = (L ⁻¹' S).indicator g := by
    funext y
    by_cases hy : L y ∈ S
    · simp [indicator, hy, hgL]
    · simp [indicator, hy]
  rw [← e]
  exact hL.lintegral_comp (hg.indicator hS)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Relabelling invariance of the auxiliary time marginals** (the corresponding source passage, "symmetry among the
omitted labels"): for the global strong solution of the ζ-regularized auxiliary system with a
Lipschitz prescribed field and an `ℱ₀`-measurable launch with a symmetric Lebesgue density,
`E h(relabel σ (Y_t)) = E h(Y_t)` for every permutation `σ`, bounded measurable `h`, `t ≥ 0`. -/
theorem zetaAux_integral_relabel [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (σ : Equiv.Perm (Fin N)) (hG₀σ : ∀ y, G₀ (relabel σ y) = G₀ y)
    {t : ℝ} (ht : 0 ≤ t) {h : PS N → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ y, |h y| ≤ c) :
    ∫ ω, h (relabel σ (Y t ω)) ∂P = ∫ ω, h (Y t ω) ∂P := by
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hLm : Measurable (relabel σ) := (relabel σ).continuous.measurable
  refine integral_comp_equivariant hW (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N)
    hY₀ hY (relabel σ) (Equiv.prodCongr σ.symm (Equiv.refl (Fin 3)))
    (zetaAuxDrift_relabel ψ ξ ζ a b E σ) (relabel_noiseVec ν σ) ?_ ht hh hc
  rw [show (fun ω => relabel σ (Y₀ ω)) = (relabel σ) ∘ Y₀ from rfl,
    ← Measure.map_map hLm hY₀m, hlaw]
  exact map_withDensity_of_invariant (measurePreserving_relabel σ)
    (ENNReal.measurable_ofReal.comp hG₀m) fun y => by rw [hG₀σ]

end TerminalFieldCoulomb.Hierarchy
