module
public import KineticRiesz.Pro.ClassQuadrature

/-! Exact acceleration decomposition with a deterministic quadrature remainder.
The missing diagonal has the sign dictated by centering over j ≠ i. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s β η lam A A' A'' : ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem difference_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (i : Fin n) (a b : E) (w : Fin n → ℝ) (Jr J F : Fin n → E)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (h : a = b + ∑ j ∈ Finset.univ.erase i, w j • Jr j)
    {e : ℝ} (he : 0 ≤ e) (hJ : ∀ j, i ≠ j → ‖Jr j - J j‖ ≤ e) :
    ‖a - (b + ∑ j, w j • F j) -
       (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, ((n : ℝ) * w j) • (J j - F j)
         + w i • F i‖ ≤ e := by
  have heq : a - (b + ∑ j, w j • F j) -
       (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, ((n : ℝ) * w j) • (J j - F j)
         + w i • F i = ∑ j ∈ Finset.univ.erase i, w j • (Jr j - J j) := by
    rw [h, ← Finset.sum_erase_add _ (fun j => w j • F j) (Finset.mem_univ i), Finset.smul_sum]
    simp_rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (show (n : ℝ) ≠ 0 by positivity),
      one_mul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, w j * e := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hJ j (Finset.mem_erase.mp hj).1.symm) (hw j)
    _ ≤ ∑ j, w j * e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => mul_nonneg (hw j) he)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

variable {K : Set (Pos d)} {δ T Csp : ℝ} {μ : Phase d → ℝ}
theorem quadrature_bound (hq : 2 * q ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (hq0 : 0 < q) (hβ : 0 < β) (hl : 0 < lam) (hA : A < β)
    (hG : IsGridFamily q β η lam nG m sd) (hK : IsCompact K) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ (Y : ℝ → Config d (nG N) → Config d (nG N)) S acc,
      survivors s hq lam A A' A'' K δ T Csp N (m N) (sd N) Y S acc →
    ∀ (Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d) (x : Config d (nG N)), x ∈ S →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ M V : ℝ,
        (∀ j, Measurable (compDens μ Ψ j t)) →
        (∀ j α z, compDens μ Ψ j t (phaseRotation q hq α z) = compDens μ Ψ j t z) →
        (∀ j z, |compDens μ Ψ j t z| ≤ M) →
        (∀ j z, compDens μ Ψ j t z ≠ 0 → ‖z‖ ≤ V) →
        ‖acc t x i - (selfForce s q hq N (sd N i) (Y t x i).1 +
          compField s μ (gridWeight N (sd N)) Ψ t (Y t x i).1) -
          fluct s hq N (sd N) μ Ψ t i (Y t x i) (Y t x) +
          gridWeight N (sd N) i •
            ∫ y, rieszForce s ((Y t x i).1 - y.1) ∂densMeas (compDens μ Ψ i t)‖ ≤
            (nG N : ℝ) ^ (-L) := by
  have hn := ThClassFbGrowth.tendsto_nG hG hβ hl
  have hsum := LemEstCloseEv.gridWeight_sum_ev (fun _ => ⟨m,hG⟩) (fun h => absurd h hq0.ne')
  filter_upwards [cube_error hq hs0 hs hp hq0 hβ hl hA hG hK hδ L,
    hn.eventually (eventually_gt_atTop 0), hsum] with N hN hn' hw
  have hn0 : 0 < nG N := by exact_mod_cast (show 0 < (nG N : ℝ) from hn')
  intro Y S acc hsurv Ψ x hx i t ht M V hm hi hM hV
  obtain ⟨spec, exc, _, hcube, _, _, hh⟩ := hsurv
  obtain ⟨_, _, hacc, hxK, hsep, _⟩ := hh x hx
  have havg (j) := angular_mean (d := d) (by omega) hq hs0 (by linarith)
    (hm j) (hi j) (hM j) (hV j) (Y t x i).1
  unfold fluct centeredKernel compField
  simp_rw [havg]
  refine difference_bound hn0 i _ _ (gridWeight N (sd N)) _
    (fun j => angAvgForce s q hq (Y t x i).1 (Y t x j).1)
    (fun j => ∫ y, rieszForce s ((Y t x i).1 - y.1) ∂densMeas (compDens μ Ψ j t))
    (ThClassFb.gridWeight_nonneg _ _) hw (hacc i t ht) (by positivity) ?_
  intro j hij
  dsimp only
  split
  · rename_i h
    exact hN _ (hxK t ht i).1 _ (hxK t ht j).1 (hxK t ht i).2 (hxK t ht j).2
      (hsep t ht i j hij) j (hcube j h.2)
  · rw [sub_self, norm_zero]; positivity

end KineticRiesz.Pro.Class
