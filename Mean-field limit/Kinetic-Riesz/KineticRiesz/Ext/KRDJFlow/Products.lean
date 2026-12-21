module
public import KineticRiesz.Ext.KRDJFlow.Step
public import KineticRiesz.Frozen.LaneE.IsMultiTimeExtension

/-! Iterate the exact backward recursion of IsMultiTimeExtension. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}


private theorem carry_prod {m : ℕ} (w : Fin m → ℂ) (C : ℕ → ℂ)
    (hend : C m = 1) (hstep : ∀ j : Fin m, C j.val = w j * C (j.val + 1)) :
    C 0 = ∏ j, w j := by
  induction m generalizing C with
  | zero => simpa using hend
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have htail := ih (fun j => w j.succ) (fun k => C (k+1)) hend
      (fun j => hstep j.succ)
    exact (hstep 0).trans (congrArg (w 0 * ·) htail)

theorem survivor_product {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ}
    (hweak : WeakTrace (N := N) K T)
    {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ} (hmono : StrictMono t) (ht : ∀ j, t j ∈ Icc 0 T)
    (h : Fin m → BoundedContinuousFunction (Config d N) ℂ) {Φ : Fin m → ℝ → (Config d N) → ℂ}
    (hΦ : ∀ j : Fin m, IsBackwardWeakSol K (t j)
      (fun Z => if hj : (j : ℕ) + 1 < m then h j Z * Φ ⟨(j : ℕ) + 1, hj⟩ (t j) Z else h j Z)
      (Φ j)) :
    ∀ᵐ z ∂(volume : Measure (Config d N)), SurvivesOn (newtonField K) T z →
      Φ ⟨0,hm⟩ 0 z = ∏ j, h j (particlePath (newtonField K) T z ⟨t j,ht j⟩) := by
  let j₀ : Fin m := ⟨0,hm⟩
  let g := fun (j : Fin m) (Z : (Config d N)) =>
    if hj : (j : ℕ)+1 < m then h j Z * Φ ⟨(j : ℕ)+1,hj⟩ (t j) Z else h j Z
  let Yt := fun (z : (Config d N)) (j : Fin m) => particlePath (newtonField K) T z ⟨t j,ht j⟩
  have hT := (ht j₀).1.trans (ht j₀).2
  have hstart := survivor_step hK2 hKb hs hweak le_rfl (ht j₀).1 (ht j₀).2 (hΦ j₀)
  have hrec : ∀ᵐ z ∂(volume : Measure (Config d N)), ∀ j : Fin m, ∀ hj : (j:ℕ)+1 < m,
      SurvivesOn (newtonField K) T z →
      Φ ⟨(j:ℕ)+1,hj⟩ (t j) (Yt z j) =
        g ⟨(j:ℕ)+1,hj⟩ (Yt z ⟨(j:ℕ)+1,hj⟩) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
    let k : Fin m := ⟨(j:ℕ)+1,hj⟩
    have hlt : j < k := Fin.lt_def.mpr (Nat.lt_succ_self _)
    exact survivor_step hK2 hKb hs hweak (ht j).1 (hmono hlt).le (ht k).2 (hΦ k)
  filter_upwards [hstart,hrec] with z h0 hr hz
  have hpath : particlePath (newtonField K) T z ⟨0,le_rfl,hT⟩ = z := by
    obtain ⟨Z,hZ⟩ := hz
    exact (particlePath_eq_of_isCFSolution ((N:ℝ)-1)⁻¹ hK2 hKb hs hZ ⟨0,le_rfl,hT⟩).trans hZ.1
  have hz₀ : Φ j₀ 0 z = g j₀ (Yt z j₀) := by
    have hh := h0 hz
    rw [hpath] at hh
    exact hh
  let C : ℕ → ℂ := fun n => if hn : n < m then g ⟨n,hn⟩ (Yt z ⟨n,hn⟩) else 1
  have hc : C 0 = g j₀ (Yt z j₀) := by simp only [C, dite_eq_left (show 0 < m from hm), j₀]
  refine (hz₀.trans hc.symm).trans (carry_prod (fun i => h i (Yt z i)) C (by simp [C]) ?_)
  intro j
  dsimp only [C]
  rw [dite_eq_left j.isLt]
  change g j (Yt z j) = _
  unfold g
  by_cases hj : (j:ℕ)+1 < m
  · rw [dite_eq_left hj, dite_eq_left hj, hr j hj hz]
  · rw [dite_eq_right hj,dite_eq_right hj,mul_one]

#check survivor_product
#print axioms survivor_product
end KineticRiesz.Pro.DJ
