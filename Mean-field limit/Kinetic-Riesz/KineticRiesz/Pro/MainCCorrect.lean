module
public import KineticRiesz.Pro.MainCClip

/-! The corrected density and its exact derivative along the Newton field.
The index set consists of retained dyadic scales and the clip is applied
after the primitive has incorporated the displacement. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
noncomputable section

variable {d N : ℕ}

def correction (s : Finset ℕ) (l : ℕ → ℝ)
    (S : ℕ → ℝ × Config d N → ℝ) (p : ℝ × Config d N) : ℝ :=
  ∑ j ∈ s, clip (l j) (S j p)

def corrected (f : ℝ → Phase d → ℝ) (s : Finset ℕ) (l : ℕ → ℝ)
    (S : ℕ → ℝ × Config d N → ℝ) (t : ℝ) (Z : Config d N) : ℝ :=
  prodDensity (f t) Z * Real.exp (-correction s l S (t,Z))

theorem corrected_bounds {f : ℝ → Phase d → ℝ} {s : Finset ℕ} {l : ℕ → ℝ}
    {m : ℝ} (hl : ∀ j ∈ s, 0 < l j) (hm : ∑ j ∈ s, 2 * l j ≤ m)
    (S : ℕ → ℝ × Config d N → ℝ) {t : ℝ} (hn : ∀ z, 0 ≤ f t z) (Z : Config d N) :
    0 ≤ corrected f s l S t Z ∧
    Real.exp (-m) * prodDensity (f t) Z ≤ corrected f s l S t Z ∧
    corrected f s l S t Z ≤ Real.exp m * prodDensity (f t) Z := by
  have hc : |correction s l S (t,Z)| ≤ m :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      fun j hj => clip_le (hl j hj) (S j (t,Z))).trans hm)
  have hp : 0 ≤ prodDensity (f t) Z := Finset.prod_nonneg fun i _ => hn (Z i)
  rw [corrected, mul_comm]
  exact ⟨mul_nonneg (Real.exp_pos _).le hp,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp hc).2)) hp,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp hc).1)) hp⟩

theorem lip_correction {E : Type} [PseudoMetricSpace E] (s : Finset ℕ) (l : ℕ → ℝ)
    {S : ℕ → E → ℝ} (hS : ∀ j ∈ s, LocallyLipschitz (S j)) :
    LocallyLipschitz fun p => ∑ j ∈ s, clip (l j) (S j p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LocallyLipschitz.const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := (clip_lipschitz (l a)).locallyLipschitz.comp (hS a (Finset.mem_insert_self _ _))
    have h2 := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    exact hm.locallyLipschitz.comp (h1.prodMk h2)

theorem corrected_lip {f : ℝ → Phase d → ℝ} {s : Finset ℕ} (l : ℕ → ℝ)
    {S : ℕ → ℝ × Config d N → ℝ} {T : ℝ}
    (hP : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
       (fun p : ℝ × Config d N => prodDensity (f p.1) p.2))
    (hS : ∀ j ∈ s, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (S j)) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
      (fun p : ℝ × Config d N => corrected f s l S p.1 p.2) := by
  have hc := lip_correction s l (S := fun j => (Icc (0 : ℝ) T ×ˢ univ).domRestrict (S j))
    fun j hj => (hS j hj).restrict
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * Real.exp (-p.2)) := by fun_prop
  exact locallyLipschitzOn_iff_restrict.mpr (hm.locallyLipschitz.comp (hP.restrict.prodMk hc))

def material (K : Pos d → Pos d) (R : ℝ × Config d N → ℝ)
    (t : ℝ) (Z : Config d N) : ℝ :=
  fderiv ℝ R (t,Z) (1, newtonField K Z)

theorem material_correction (K : Pos d → Pos d) {s : Finset ℕ}
    (l : ℕ → ℝ) {S : ℕ → ℝ × Config d N → ℝ} {t : ℝ} {Z : Config d N}
    (hS : ∀ j ∈ s, DifferentiableAt ℝ (S j) (t,Z)) :
    DifferentiableAt ℝ (correction s l S) (t,Z) ∧
    material K (correction s l S) t Z =
      ∑ j ∈ s, clipSlope (l j) (S j (t,Z)) * material K (S j) t Z := by
  have hd (j : ℕ) (hj : j ∈ s) :
      HasFDerivAt (fun p => clip (l j) (S j p))
        (clipSlope (l j) (S j (t,Z)) • fderiv ℝ (S j) (t,Z)) (t,Z) := by
    have h := (clip_deriv (l j) (S j (t,Z))).hasFDerivAt.comp (t,Z) (hS j hj).hasFDerivAt
    apply h.congr_fderiv
    ext v <;> simp [mul_comm]
  have hc := HasFDerivAt.fun_sum hd
  refine ⟨hc.differentiableAt, ?_⟩
  unfold material correction
  rw [hc.fderiv]
  simp

theorem log_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P R : E → ℝ} {x : E} (v : E) (hP : DifferentiableAt ℝ P x)
    (hR : DifferentiableAt ℝ R x) (hn : P x ≠ 0) :
    fderiv ℝ (fun y => P y * Real.exp (-R y)) x v / (P x * Real.exp (-R x)) =
      fderiv ℝ P x v / P x - fderiv ℝ R x v := by
  have h := hP.hasFDerivAt.mul hR.hasFDerivAt.neg.exp
  change fderiv ℝ (P * fun y => Real.exp ((-R) y)) x v / _ = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.neg_apply]
  have hne := (Real.exp_pos (- R x)).ne'
  field_simp
  ring

theorem log_corrected_eq {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ}
    (hs : IsWeightedCharSol K w f₀ T f Φ)
    (hT : 0 < T) (htr : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hsur : Function.Surjective (Φ t))
    (hN : 2 ≤ N) (Z : Config d N)
    (h : DifferentiableAt ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z))
    (hne : prodDensity (f t) Z ≠ 0) {s : Finset ℕ} (l : ℕ → ℝ)
    {S : ℕ → ℝ × Config d N → ℝ} (hS : ∀ j ∈ s, DifferentiableAt ℝ (S j) (t,Z)) :
    logDerivAlong (newtonField K) (corrected f s l S) t Z = ustat (fluct K (f t)) Z -
      ∑ j ∈ s, clipSlope (l j) (S j (t,Z)) * material K (S j) t Z := by
  obtain ⟨hc,hc'⟩ := material_correction K l hS
  rw [← log_product_eq hs hT htr ht hsur hN Z h hne, ← hc', logDerivAlong,
    logDerivAlong, ite_eq_right hne, ite_eq_right (show corrected f s l S t Z ≠ 0 from
      mul_ne_zero hne (Real.exp_pos _).ne')]
  exact log_change (1, newtonField K Z) h hc hne

#print axioms log_corrected_eq
#print axioms corrected_lip
#print axioms corrected_bounds
end
end KineticRiesz.Pro.MainC
