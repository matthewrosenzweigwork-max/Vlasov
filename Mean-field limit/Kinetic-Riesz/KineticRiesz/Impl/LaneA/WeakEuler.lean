module

public import KineticRiesz.Impl.LaneA.WeakLogCost
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Euler distortion on probability differences. The actual drift need
not be continuous: the pair inequality is only required on a common
full-measure subset. The surrogate map may be chosen separately. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {a b : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {φ : X → ℝ}

theorem lc_int (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : Test (lc a b) φ) :
    Integrable φ μ :=
  Integrable.of_bound (lc_test_lip ha hb hφ).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ.pos _)]; exact hφ.ub _)

def D (a b : ℝ) (μ ν : Measure X) :=
  ⨆ φ : {φ : X → ℝ // Test (lc a b) φ}, (∫ x, φ.val x ∂μ) - ∫ x, φ.val x ∂ν

omit [IsProbabilityMeasure ν] in
theorem test_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : Test (lc a b) φ) :
    (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ D a b μ ν := by
  refine le_ciSup (f := fun ψ : {φ : X → ℝ // Test (lc a b) φ} =>
    (∫ x, ψ.val x ∂μ) - ∫ x, ψ.val x ∂ν) ?_ ⟨φ,hφ⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨ψ,hψ⟩,rfl⟩
  refine (sub_le_self _ (integral_nonneg hψ.pos)).trans ?_
  have he := integral_mono (lc_int (μ := μ) ha hb hψ) (integrable_const (1 : ℝ)) hψ.ub
  simpa using he

omit [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem D_le (ha : 0 ≤ a) (hb : 0 ≤ b) {C : ℝ}
    (h : ∀ φ : X → ℝ, Test (lc a b) φ → (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ C) :
    D a b μ ν ≤ C := by
  let : Nonempty {φ : X → ℝ // Test (lc a b) φ} :=
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one,
      fun x y => by simpa using lc_pos ha hb x y⟩⟩
  exact ciSup_le fun ψ => h ψ.val ψ.property

theorem D_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (μ : Measure X) [IsProbabilityMeasure μ] :
    D a b μ μ = 0 := by
  refine le_antisymm (D_le ha hb fun _ _ => sub_self _ |>.le) ?_
  have h : Test (lc a b) (fun _ : X => (0 : ℝ)) :=
    ⟨fun _ => le_rfl, fun _ => zero_le_one,fun x y => by simpa using lc_pos ha hb x y⟩
  simpa using (test_le (μ := μ) (ν := μ) ha hb h)

theorem euler_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : Test (lc a b) φ)
    (F : X → X) (hF : Continuous F) (e : X → ℝ)
    (hμ : Integrable e μ) (hν : Integrable e ν)
    (A : Set X) (hAμ : ∀ᵐ x ∂μ, x ∈ A) (hAν : ∀ᵐ x ∂ν, x ∈ A)
    (hpos : ∀ x ∈ A, 0 ≤ e x)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, lc a b (F x) (F y) ≤ lc a b x y + e x + e y) :
    (∫ x, φ (F x) ∂μ) - (∫ x, φ (F x) ∂ν) ≤
      D a b μ ν + (∫ x, e x ∂μ) + (∫ x, e x ∂ν) := by
  classical
  let r (x : X) : ℝ := if x ∈ A then e x else 1
  have hr (x : X) : 0 ≤ r x := by
    unfold r;split
    · exact hpos x ‹_›
    · exact zero_le_one
  have hd (x y : X) : lc a b (F x) (F y) ≤ lc a b x y + r x + r y := by
    have hu : lc a b (F x) (F y) ≤ 1 := min_le_left _ _
    have hn := lc_pos ha hb x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · simpa [r,hx,hy] using hpair x hx y hy
      · have h := hr x
        rw [show r y = 1 by simp [r,hy]]
        linarith
    · have h := hr y
      rw [show r x = 1 by simp [r,hx]]
      linarith
  obtain ⟨hψ,hcmp⟩ := env_bounds (lc_cost ha hb) hr hφ hd
  let ψ := env (lc a b) r φ F
  have hf (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable (fun x => φ (F x)) ρ :=
    Integrable.of_bound ((lc_test_lip ha hb hφ).continuous.comp hF).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        change ‖φ (F x)‖ ≤ 1
        rw [Real.norm_of_nonneg (hφ.pos _)]; exact hφ.ub _)
  have hbb (x : X) (hx : x ∈ A) : |φ (F x) - ψ x| ≤ e x := by
    simpa [ψ,r,hx] using hcmp x
  have h1 : (∫ x, φ (F x) ∂μ) ≤ (∫ x, ψ x ∂μ) + (∫ x, e x ∂μ) := by
    have hi : Integrable ψ μ := lc_int ha hb hψ
    rw [← integral_add hi hμ]
    apply integral_mono_ae (hf μ) (hi.add hμ)
    filter_upwards [hAμ] with x hx
    change φ (F x) ≤ ψ x + e x
    linarith [(abs_le.mp (hbb x hx)).2]
  have h2 : (∫ x, ψ x ∂ν) ≤ (∫ x, φ (F x) ∂ν) + (∫ x, e x ∂ν) := by
    have hi : Integrable ψ ν := lc_int ha hb hψ
    rw [← integral_add (hf ν) hν]
    apply integral_mono_ae hi ((hf ν).add hν)
    filter_upwards [hAν] with x hx
    change ψ x ≤ φ (F x) + e x
    linarith [(abs_le.mp (hbb x hx)).1]
  have h3 : (∫ x, ψ x ∂μ) - (∫ x, ψ x ∂ν) ≤ D a b μ ν := test_le ha hb hψ
  linarith

omit [IsProbabilityMeasure ν] in
theorem recover_test {C R : ℝ}
    (h : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b → D a b μ ν ≤ C + a * R)
    (hp : ∀ x, 0 ≤ φ x) (hu : ∀ x, φ x ≤ 1)
    {M : ℝ≥0} (hl : LipschitzWith M φ) :
    (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ C := by
  have ht (a : ℝ) (ha : 0 < a) :
      (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ C + a * R := by
    obtain ⟨b,hb,hm⟩ := lc_majorizes (X := X) ha M M.coe_nonneg
    refine (test_le ha.le hb (show Test (lc a b) φ from ⟨hp,hu,?_⟩)).trans (h _ ha _ hb)
    intro x y
    refine le_trans (le_min ?_ (by linarith [hu x,hp y])) (hm x y)
    have hx := hl.dist_le_mul x y
    rw [Real.dist_eq] at hx
    exact (le_abs_self _).trans hx
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh := ht (ε / (1 + |R|)) (by positivity)
  have hr : ε / (1 + |R|) * R ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self R) hε.le]
  linarith

section Euler
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem surrogate_pair (ha : 0 ≤ a) (hb : 0 ≤ b) {h : ℝ} (hh : 0 ≤ h)
    (U V : Y → Y) (B : Y → ℝ) (x y : Y) (hx : 0 ≤ B x) (hy : 0 ≤ B y)
    (hxy : dist (V x) (V y) ≤ (B x + B y) * dist x y) :
    lc a b (x + h • U x) (y + h • U y) ≤ lc a b x y +
      h * (a * B x + a*b * dist (U x) (V x)) + h * (a * B y + a*b * dist (U y) (V y)) := by
  let F := fun z : Y => z + h • V z
  let G := fun z : Y => z + h • U z
  have hp : 0 ≤ h * (B x + B y) := mul_nonneg hh (add_nonneg hx hy)
  have hf : dist (F x) (F y) ≤ (1 + h * (B x + B y)) * dist x y := by
    apply (dist_add_add_le x (h • V x) y (h • V y)).trans
    rw [dist_eq_norm_sub,dist_eq_norm_sub, ← smul_sub, norm_smul,Real.norm_of_nonneg hh]
    rw [dist_eq_norm_sub,dist_eq_norm_sub] at hxy
    nlinarith [mul_le_mul_of_nonneg_left hxy hh]
  have he (z : Y) : lc a b (G z) (F z) ≤ a*b * (h * dist (U z) (V z)) := by
    apply (lc_lip ha hb _ _).trans_eq
    unfold F G
    rw [dist_add_left,dist_eq_norm_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hh,
      dist_eq_norm_sub]
  have hc := lc_cost (X := Y) ha hb
  have ht := hc.triangle (F x) (F y) (G y)
  rw [hc.symm (F y) (G y)] at ht
  change lc a b (G x) (G y) ≤ _
  have hq := (hc.triangle (G x) (F x) (G y)).trans (add_le_add (he x)
    (ht.trans (add_le_add (lc_distortion ha hb F x y hp hf) (he y))))
  exact hq.trans_eq (by ring)

end Euler

end KineticRiesz.Impl.LaneA.WeakEnvelope
