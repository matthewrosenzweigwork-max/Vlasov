module
public import KineticRiesz.Ext.KRTagMoment.Integrate
public import KineticRiesz.Ext.KRTagMoment.Telescope
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {χ : Pos d → ℝ} {β : ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {X : ℝ → Config d N} {i : Fin N}

def labelLaw (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (β : ℝ)
    (X : ℝ → Config d N) (i : Fin N) (l : ℕ) : Prop :=
  ∀ j : Fin N, i ≠ j → ShellLaw T
    (fun u => dShell K χ f T l (clampT T u) (X u i) (X u j))
    (fun u => Apair K χ f Zf β l (clampT T u) (X u i) (X u j))
    (fun u => velPairFDeriv (Bpair K χ f Zf β l (clampT T u)) (X u i) (X u j)
      (errorForce K (f (clampT T u)) (X u) i, errorForce K (f (clampT T u)) (X u) j))
    (fun u => Bpair K χ f Zf β l (clampT T u) (X u i) (X u j))

theorem averaged_label {l : ℕ} (h : labelLaw K χ f Zf β X i l) :
    ShellLaw T
      (fun u => averaged i (dShell K χ f T l (clampT T u)) (X u))
      (fun u => averaged i (Apair K χ f Zf β l (clampT T u)) (X u))
      (fun u => tagDerivative K (f (clampT T u)) (Bpair K χ f Zf β l (clampT T u)) i (X u))
      (fun u => averaged i (Bpair K χ f Zf β l (clampT T u)) (X u)) :=
  (ShellLaw.sum (Finset.univ.erase i)
    (fun j hj => h j (Finset.mem_erase.mp hj).1.symm)).scale (Real.sqrt N / (N-1:ℝ))

def retainedObservation (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (β : ℝ)
    (lo hi : ℕ) (i : Fin N) (Z : Config d N) (t : Icc (0:ℝ) T) :=
  ENNReal.ofReal (cost K χ f Zf β lo hi i t (particlePath (newtonField K) T Z t))

theorem cost_bounds (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (β : ℝ)
    (lo hi : ℕ) (i : Fin N) (t : Icc (0:ℝ) T) (Z : Config d N) :
    ‖∑ l ∈ Finset.Ico lo hi, averaged i (Bpair K χ f Zf β l t) Z‖ₑ ≤
      ENNReal.ofReal (cost K χ f Zf β lo hi i t Z) ∧
    ‖(∑ l ∈ Finset.Ico lo hi, averaged i (Apair K χ f Zf β l t) Z) -
      (∑ l ∈ Finset.Ico lo hi, tagDerivative K (f t) (Bpair K χ f Zf β l t) i Z)‖ₑ ≤
      ENNReal.ofReal (cost K χ f Zf β lo hi i t Z) := by
  constructor
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ => ?_)
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  · rw [← ofReal_norm,← Finset.sum_sub_distrib]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (le_add_of_nonneg_left (norm_nonneg _)) le_rfl)

#print axioms averaged_label
#print axioms cost_bounds
end KineticRiesz.Pro.Tagged
