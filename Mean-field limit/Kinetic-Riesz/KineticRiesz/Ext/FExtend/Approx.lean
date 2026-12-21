module
public import KineticRiesz.Ext.FExtend.Cover

/-! Approximation from below by finite combinations of products. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace KineticRiesz.Pro.Fluct.Ext
variable {m : ℕ} {H : Type} [PseudoMetricSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
local notation "X" => (Fin m → H)
local notation "Tests" => (Fin m → H →ᵇ ℝ)

theorem step_le {a b c w : ℝ} (hw : w ∈ Icc 0 1) (ha : a ≤ c) (hb : b ≤ c) :
    a - (a-b)*w ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw.2),
    mul_nonneg (sub_nonneg.mpr hb) hw.1]

theorem le_step {a b c w : ℝ} (hw : w ∈ Icc 0 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ a - (a-b)*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw.2),
    mul_nonneg (sub_nonneg.mpr hb) hw.1]

theorem approx_seq [Nonempty X] (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (ν : Measure X) [IsFiniteMeasure ν]
    (h : ∀ f : Tests, Tendsto (fun n => ∫ x, eval f x ∂μ n) atTop (𝓝 (∫ x, eval f x ∂ν)))
    (φ : X →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℕ → X → ℝ, (∀ n, Good μ ν (U n)) ∧
      (∀ n x, U n x ∈ Icc (-‖φ‖-2*ε) (φ x)) ∧
      ∀ x, ∀ᶠ n in atTop, φ x - 2*ε ≤ U n x := by
  obtain ⟨w,c,hw,hosc,hcover⟩ := countable_cutoffs φ hε
  let U : ℕ → X → ℝ := Nat.rec (fun _ => -‖φ‖-2*ε)
    (fun i u x => u x - (u x - (c i-ε))*eval (w i) x)
  have hs (n : ℕ) (x : X) :
      U (n+1) x = U n x - (U n x - (c n-ε))*eval (w n) x := rfl
  have hb (x : X) : -‖φ‖ ≤ φ x := (abs_le.mp
    (by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x : |φ x| ≤ ‖φ‖)).1
  refine ⟨U,?_,?_,?_⟩
  · intro n
    induction n with
    | zero => exact good_const h _
    | succ i ih => exact ih.sub ((ih.sub (good_const h (c i-ε))).mul_eval (w i))
  · intro n x
    induction n with
    | zero => exact ⟨le_rfl,show -‖φ‖-2*ε ≤ φ x by linarith [hb x]⟩
    | succ i ih =>
      rw [hs]
      by_cases he : eval (w i) x = 0
      · simpa only [he,mul_zero,sub_zero] using ih
      have h1 := abs_le.mp (hosc i x he)
      exact ⟨le_step (hw i x) ih.1 (by linarith [hb x]),step_le (hw i x) ih.2 (by linarith)⟩
  intro x
  obtain ⟨i,hi⟩ := hcover x
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  induction n,hn using Nat.le_induction with
  | base =>
    rw [hs,hi]
    linarith [(abs_le.mp (hosc i x (by rw [hi]; norm_num))).2]
  | succ j _ ih =>
    rw [hs]
    by_cases he : eval (w j) x = 0
    · simpa only [he,mul_zero,sub_zero] using ih
    exact le_step (hw j x) ih (by linarith [(abs_le.mp (hosc j x he)).2])

#print axioms approx_seq
end KineticRiesz.Pro.Fluct.Ext
