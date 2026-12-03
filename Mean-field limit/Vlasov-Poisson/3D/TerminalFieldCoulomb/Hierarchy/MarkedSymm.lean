import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedFubini
import TerminalFieldCoulomb.Hierarchy.AuxRelabel
import TerminalFieldCoulomb.Hierarchy.AuxModification

/-!
# Symmetry among the omitted labels (`cmp_marked_eq`, the corresponding source passage)

* `omSwap p q`: the transposition of the omitted labels `k + p`, `k + q`; it fixes the retained
  labels, and `omProj l ∘ relabel (omSwap p q) = omProj (swap p q l)`.
* `markOm_relabel`, `markRet_relabel`, `clipTerm` (via `clipTerm_perm`): the omitted-label forces
  are relabelling-equivariant.
* `zetaAux_density_relabel`: if `G` is a density of the time-`s` marginal of the ζ-regularized
  auxiliary process launched from a symmetric density `G₀`, then
  `∫ G(y) h(relabel σ y) dy = ∫ G(y) h(y) dy` for bounded measurable `h` (from
  `zetaAux_integral_relabel`; the noise is used through a continuous modification `W'`, A35 (ii)).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- The transposition of the omitted labels `k + p` and `k + q`. -/
def omSwap (p q : Fin m) : Equiv.Perm (Fin (k + m)) := Equiv.swap (Fin.natAdd k p) (Fin.natAdd k q)

theorem omSwap_castAdd (p q : Fin m) (i : Fin k) :
    omSwap (k := k) p q (Fin.castAdd m i) = Fin.castAdd m i := by
  unfold omSwap
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
  · intro e; have := congrArg Fin.val e; simp at this; omega

theorem omSwap_natAdd (p q l : Fin m) :
    omSwap (k := k) p q (Fin.natAdd k l) = Fin.natAdd k (Equiv.swap p q l) :=
  (Fin.natAdd_injective m k).swap_apply p q l

theorem retProj_relabel_omSwap (p q : Fin m) (y : PS (k + m)) :
    retProj k m (relabel (omSwap p q) y) = retProj k m y := by
  funext i; simp [omSwap_castAdd]

theorem omProj_relabel_omSwap (p q l : Fin m) (y : PS (k + m)) :
    omProj k m l (relabel (omSwap p q) y) = omProj k m (Equiv.swap p q l) y := by
  simp [omSwap_natAdd]

theorem prod_erase_perm {M : Type*} [CommMonoid M] (τ : Equiv.Perm (Fin m)) (j : Fin m)
    (g : Fin m → M) : ∏ l ∈ Finset.univ.erase j, g (τ l) = ∏ l ∈ Finset.univ.erase (τ j), g l :=
  Finset.prod_equiv τ (fun l => by simp [τ.injective.ne_iff]) fun _ _ => rfl

theorem sum_erase_perm {M : Type*} [AddCommMonoid M] (τ : Equiv.Perm (Fin m)) (j : Fin m)
    (g : Fin m → M) : ∑ l ∈ Finset.univ.erase j, g (τ l) = ∑ l ∈ Finset.univ.erase (τ j), g l :=
  Finset.sum_equiv τ (fun l => by simp [τ.injective.ne_iff]) fun _ _ => rfl

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

theorem markRet_relabel (p q j : Fin m) (y : PS (k + m)) :
    markRet ψ ζ a j (relabel (omSwap p q) y) = markRet ψ ζ a (Equiv.swap p q j) y := by
  simp [markRet, omSwap_natAdd, omSwap_castAdd]

theorem markOm_relabel (p q j : Fin m) (y : PS (k + m)) :
    markOm ψ ζ a j (relabel (omSwap p q) y) = markOm ψ ζ a (Equiv.swap p q j) y := by
  unfold markOm
  congr 1
  simp only [relabel_apply, omSwap_natAdd]
  exact sum_erase_perm (Equiv.swap p q) j
    (fun l => kLoc ψ ζ a (y.1 (Fin.natAdd k (Equiv.swap p q j)) - y.1 (Fin.natAdd k l)))

theorem clipTerm_relabel (σ : Equiv.Perm (Fin (k + m))) (s : ℝ) (y : PS (k + m))
    (i : Fin (k + m)) :
    clipTerm ψ ξ a b E (k + m) s (relabel σ y).1 i = clipTerm ψ ξ a b E (k + m) s y.1 (σ i) :=
  clipTerm_perm ψ ξ a b E s σ y.1 i

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}

/-- **Relabelling invariance of the density of `G_N`** (the corresponding source passage). -/
theorem zetaAux_density_relabel [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y)
    {s : ℝ} (hs : 0 ≤ s) {G : PS N → ℝ}
    (hG : ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) → ∫ ω, h (Y s ω) ∂P = ∫ z, G z * h z)
    (σ : Equiv.Perm (Fin N)) {h : PS N → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ y, |h y| ≤ c) :
    ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y := by
  have hY' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  have hLm : Measurable (relabel σ) := (relabel σ).continuous.measurable
  rw [← hG h hh ⟨c, hc⟩, ← hG (fun y => h (relabel σ y)) (hh.comp hLm) ⟨c, fun y => hc _⟩]
  exact zetaAux_integral_relabel hW' hψ hξ hζ ha hb hbpos hE hY₀ hY' hG₀m hlaw σ (hG₀σ σ) hs hh hc

end TerminalFieldCoulomb.Hierarchy
