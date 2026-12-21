module
public import KineticRiesz.Ext.KRObs.Perturb
public import KineticRiesz.Ext.KRObs.Array
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

variable {n : ℕ}

theorem norm_control {k : ℝ} (hk : 1 < k) (p q x y : Arr d n)
    (h : ∀ i, k * dist (p i) (q i) ≤ k * dist (x i) (y i) + (k-1) * dist p q) :
    dist p q ≤ k * dist x y := by
  have hk0 : 0 < k := by linarith
  let B := k * dist x y + (k-1)*dist p q
  have hB : 0 ≤ B := by
    have : 0 ≤ k-1 := by linarith
    unfold B; positivity
  have hb : dist p q ≤ B / k := by
    apply (dist_pi_le_iff (div_nonneg hB hk0.le)).mpr
    intro i
    rw [le_div_iff₀ hk0, mul_comm]
    exact (h i).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) hk0.le) _)
  have := (le_div_iff₀ hk0).mp hb
  dsimp [B] at this
  linarith

def factor (d : ℕ) (ε : ℝ) : ℝ≥0 :=
  ⟨Real.exp (ε / (d+(d+(d+1:ℝ)))), (Real.exp_pos _).le⟩

theorem factor_pos {ε : ℝ} (d : ℕ) (hε : 0 < ε) : 1 < (factor d ε : ℝ) :=
  Real.one_lt_exp_iff.mpr (by positivity)

theorem factor_pow (ε : ℝ) (d n : ℕ) :
    (ENNReal.ofReal (Real.exp ε))^n * (factor d ε:ℝ≥0∞)^(n*(d+(d+(d+1)))) =
    ENNReal.ofReal (Real.exp (ε*(2*n))) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact exp_factor d n

theorem observed_slice (V : Bool) (I : Finset (Fin d))
    {w : Active d → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (volume.withDensity w)]
    {K' : Set (Active d)} (hK' : MeasurableSet K')
    {h u ε : ℝ} (hh : 0 < h) {s : Set (Arr d n)} (hs : MeasurableSet s)
    {z : Arr d n → Fin n → Duo d} (hz : Measurable z)
    (h₁ : ∀ x ∈ s, ∀ i, corrected V I h (z x i) ∈ K' ∧
      w (x i) ≤ ENNReal.ofReal (Real.exp ε) * w (corrected V I h (z x i)) ∧
      observe V I u (z x i) = observe V I u (broken h (corrected V I h (z x i))))
    (h₂ : ∀ x ∈ s, ∀ y ∈ s, dist (normalize h x) (normalize h y) ≤
      (factor d ε:ℝ) * dist (normalize h (fun i => corrected V I h (z x i)))
        (normalize h (fun i => corrected V I h (z y i)))) :
    ((Measure.pi (fun _ : Fin n => volume.withDensity w)).restrict s).map
      (fun x i => observe V I u (z x i)) ≤
    ENNReal.ofReal (Real.exp (ε*(2*n))) • Measure.pi (fun _ : Fin n =>
      ((volume.withDensity w).restrict K').map (observe V I u ∘ broken h)) := by
  let f := fun x i => corrected V I h (z x i)
  let W := volume.withDensity w
  let b := observe V I u ∘ broken h
  have hb : Measurable b := (measurable_observe _ _ _).comp (measurable_broken _)
  have hf : Measurable f := by unfold f; fun_prop
  have hm := Measure.pi_map_pi (μ := fun _ : Fin n => W.restrict K')
    (f := fun _ => b) (fun _ => hb.aemeasurable)
  refine Measure.le_iff.mpr ?_
  intro B hB
  have H : Measurable (fun x i => observe V I u (z x i)) := by fun_prop
  have H' : Measurable (fun x : Arr d n => fun i => b (x i)) := by fun_prop
  rw [Measure.map_apply H hB, Measure.restrict_apply (H hB), Measure.smul_apply,
    smul_eq_mul, ←hm, Measure.map_apply H' hB, ←Measure.restrict_pi_pi,
    Measure.restrict_apply (H' hB), ←factor_pow ε d n]
  apply weight_pi (h := h) ((H hB).inter hs) ((H' hB).inter (MeasurableSet.univ_pi fun _ => hK'))
    hh hw hf
  · intro x hx
    constructor
    · change (fun i => b (f x i)) ∈ B
      rw [show (fun i => b (f x i)) = (fun i => observe V I u (z x i)) by
        funext i; exact (h₁ x hx.2 i).2.2.symm]
      exact hx.1
    exact mem_univ_pi.mpr (fun i => (h₁ x hx.2 i).1)
  · exact fun x hx y hy => h₂ x hx.2 y hy.2
  exact fun x hx i => (h₁ x hx.2 i).2.1

end KRObs
