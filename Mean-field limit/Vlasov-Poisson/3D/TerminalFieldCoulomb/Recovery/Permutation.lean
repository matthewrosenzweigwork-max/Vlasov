import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution
import TerminalFieldCoulomb.Frozen.LaunchFiltration

/-!
# Particle relabelling (`rec_space_extension`, exchangeability, deterministic part)

For a permutation `σ` of the particle labels, the relabelled launch
`(X₀ ∘ σ, V₀ ∘ σ, W ∘ σ)` of a standard launch is a standard launch (`isStandardLaunch_perm`), it has
the same launch filtration (`launchFiltration_perm`), and the relabelled solution `(X ∘ σ, V ∘ σ)`
of a global collision-free solution is a global collision-free solution of the relabelled launch
(`isGlobalCollisionFreeSolution_perm`), since the pair force is equivariant
(`pairForce_perm`).  What is *not* proved here: the equality in law of the original and the
relabelled `(launch, solution)` pair (uniqueness in law).
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb

variable {N : ℕ}

/-- The pair force is equivariant under relabelling. -/
theorem pairForce_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → Space) (i : Fin N) :
    pairForce N (fun j => x (σ j)) i = pairForce N x (σ i) := by
  unfold pairForce
  congr 1
  refine Finset.sum_equiv σ (by simp [Finset.mem_erase]) (fun j _ => rfl)

theorem comap_comp_eq {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : Ω → α)
    (ρ : α → β) (ρ' : β → α) (hρ : Measurable ρ) (hρ' : Measurable ρ') (h : ∀ a, ρ' (ρ a) = a) :
    MeasurableSpace.comap (ρ ∘ f) inferInstance = MeasurableSpace.comap f inferInstance := by
  refine le_antisymm ?_ ?_
  · have h1 : Measurable[MeasurableSpace.comap f inferInstance] (ρ ∘ f) :=
      hρ.comp (comap_measurable f)
    exact measurable_iff_comap_le.1 h1
  · have h1 : Measurable[MeasurableSpace.comap (ρ ∘ f) inferInstance] (ρ' ∘ (ρ ∘ f)) :=
      hρ'.comp (comap_measurable (ρ ∘ f))
    have e : ρ' ∘ (ρ ∘ f) = f := funext fun ω => h (f ω)
    rw [e] at h1
    exact measurable_iff_comap_le.1 h1

/-- Relabelling the particles of a launch. -/
def permX (σ : Equiv.Perm (Fin N)) {Ω : Type*} (X₀ : Ω → Fin N → Space) : Ω → Fin N → Space :=
  fun ω j => X₀ ω (σ j)

theorem measurable_perm_pi (σ : Equiv.Perm (Fin N)) {β : Type*} [MeasurableSpace β] :
    Measurable fun (x : Fin N → β) => fun j => x (σ j) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)

/-- The relabelled launch has the same filtration. -/
theorem launchFiltration_perm (σ : Equiv.Perm (Fin N)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (t : ℝ≥0) :
    launchFiltration P (fun ω j => X₀ ω (σ j)) (fun ω j => V₀ ω (σ j))
        (fun j s ω => W (σ j) s ω) t = launchFiltration P X₀ V₀ W t := by
  unfold launchFiltration
  have e1 : MeasurableSpace.comap (fun ω => ((fun j => X₀ ω (σ j)), (fun j => V₀ ω (σ j))))
      (inferInstance : MeasurableSpace ((Fin N → Space) × (Fin N → Space))) =
      MeasurableSpace.comap (fun ω => (X₀ ω, V₀ ω)) inferInstance := by
    have := comap_comp_eq (fun ω => (X₀ ω, V₀ ω))
      (fun p : (Fin N → Space) × (Fin N → Space) => ((fun j => p.1 (σ j)), (fun j => p.2 (σ j))))
      (fun p => ((fun j => p.1 (σ.symm j)), (fun j => p.2 (σ.symm j))))
      (((measurable_perm_pi σ).comp measurable_fst).prodMk ((measurable_perm_pi σ).comp measurable_snd))
      (((measurable_perm_pi σ.symm).comp measurable_fst).prodMk
        ((measurable_perm_pi σ.symm).comp measurable_snd))
      (fun p => by simp)
    exact this
  have e2 : ∀ s : ℝ≥0, MeasurableSpace.comap (fun ω j => W (σ j) s ω)
      (inferInstance : MeasurableSpace (Fin N → Space)) =
      MeasurableSpace.comap (fun ω i => W i s ω) inferInstance := fun s => by
    have := comap_comp_eq (fun ω i => W i s ω) (fun x : Fin N → Space => fun j => x (σ j))
      (fun x => fun j => x (σ.symm j)) (measurable_perm_pi σ) (measurable_perm_pi σ.symm)
      (fun x => by funext j; simp)
    exact this
  rw [e1]
  simp only [e2]

/-- The relabelled solution solves the relabelled launch. -/
theorem isGlobalCollisionFreeSolution_perm (σ : Equiv.Perm (Fin N)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ν : ℝ} {X₀ V₀ : Ω → Fin N → Space}
    {W : Fin N → ℝ≥0 → Ω → Space} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) :
    IsGlobalCollisionFreeSolution P N ν (fun ω j => X₀ ω (σ j)) (fun ω j => V₀ ω (σ j))
      (fun j s ω => W (σ j) s ω) (fun t ω j => X t ω (σ j)) (fun t ω j => V t ω (σ j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  refine ⟨fun t => ?_, fun ω i => h2 ω (σ i), ?_, ?_, ?_⟩
  · rw [launchFiltration_perm]
    exact (((measurable_perm_pi σ).comp measurable_fst).prodMk
      ((measurable_perm_pi σ).comp measurable_snd)).comp (h1 t)
  · filter_upwards [h3] with ω h
    exact ⟨by funext j; exact congrFun h.1 (σ j), by funext j; exact congrFun h.2 (σ j)⟩
  · filter_upwards [h4] with ω h t i j hij
    exact h t (σ i) (σ j) (fun e => hij (σ.injective e))
  · filter_upwards [h5] with ω h t i
    obtain ⟨hi, hx, hv⟩ := h t (σ i)
    have e : ∀ s : ℝ, pairForce N (fun j => X s.toNNReal ω (σ j)) i =
        pairForce N (X s.toNNReal ω) (σ i) := fun s => pairForce_perm σ _ i
    simp only [e]
    exact ⟨hi, hx, hv⟩

/-- A relabelled standard launch is a standard launch. -/
theorem isStandardLaunch_perm (σ : Equiv.Perm (Fin N)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
    (h : IsStandardLaunch P N f₀ X₀ V₀ W) :
    IsStandardLaunch P N f₀ (fun ω j => X₀ ω (σ j)) (fun ω j => V₀ ω (σ j))
      (fun j s ω => W (σ j) s ω) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hρ : Measurable fun p : (Fin N → Space) × (Fin N → Space) =>
      ((fun j => p.1 (σ j)), (fun j => p.2 (σ j))) :=
    ((measurable_perm_pi σ).comp measurable_fst).prodMk ((measurable_perm_pi σ).comp measurable_snd)
  have hρW : Measurable fun w : Fin N → ℝ≥0 → Space => fun j => w (σ j) :=
    measurable_perm_pi σ
  refine ⟨hρ.comp h1, fun i t => h2 (σ i) t, fun i k => h3 (σ i) k, ?_, fun i => h5 (σ i),
    ?_, ?_⟩
  · have hg : Function.Injective fun ik : Fin N × Fin 3 => (σ ik.1, ik.2) := fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (σ.injective hab.1) hab.2
    exact h4.precomp hg
  · exact h6.precomp σ.injective
  · exact h7.comp hρ hρW

end TerminalFieldCoulomb.Recovery
