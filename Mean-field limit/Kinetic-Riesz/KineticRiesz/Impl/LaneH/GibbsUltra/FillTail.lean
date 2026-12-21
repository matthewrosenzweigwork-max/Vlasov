module

public import KineticRiesz.LaneG.FailureUStat

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set Filter Topology
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Uniform domination of the filled distinct-pair submeasure and a small
actual partner contribution give the required interaction limit. The
truncated integrals are those of the sum, not just the good component. -/
theorem mean_potential_of_split {P : Measure α} {U G J : ℕ → Measure α}
    {W : α → ℝ} (hw : ∀ x, 0 ≤ W x) (hW : Measurable W) (hP : Integrable W P)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hs : ∀ N, U N = G N + J N) (hG : ∀ N, G N ≤ C • P)
    (hJ : ∀ N, Integrable W (J N))
    (hsmall : Tendsto (fun N => ∫ x, W x ∂(J N)) atTop (𝓝 0))
    (htr : ∀ M : ℕ,
      Tendsto (fun N => ∫ x, truncAt (M : ℝ) (W x) ∂(U N)) atTop
        (𝓝 (∫ x, truncAt (M : ℝ) (W x) ∂P))) :
    Tendsto (fun N => ∫ x, W x ∂(U N)) atTop (𝓝 (∫ x, W x ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * (C.toReal + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨M,hM⟩ := ((tendsto_integral_abs_sub_truncAt hP).eventually
    (eventually_lt_nhds hδ)).exists
  let Z : α → ℝ := fun x => truncAt (M : ℝ) (W x)
  have hZ : Measurable Z := (measurable_truncAt _).comp hW
  have hZW (x : α) : 0 ≤ Z x ∧ Z x ≤ W x := by
    change 0 ≤ max (-(M : ℝ)) (min (W x) M) ∧ max (-(M : ℝ)) (min (W x) M) ≤ W x
    exact ⟨(le_min (hw x) (Nat.cast_nonneg M)).trans (le_max_right _ _),
      max_le (by linarith [hw x,Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hiG (N : ℕ) : Integrable W (G N) := (hP.smul_measure hC).mono_measure (hG N)
  have hiU (N : ℕ) : Integrable W (U N) := by rw [hs]; exact (hiG N).add_measure (hJ N)
  have hiZ {μ : Measure α} (h : Integrable W μ) : Integrable Z μ :=
    h.mono' hZ.aestronglyMeasurable (ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hZW z).1]; exact (hZW z).2))
  have hTail (x : α) : 0 ≤ W x - Z x := sub_nonneg.mpr (hZW x).2
  let E := ∫ x, (W x - Z x) ∂P
  have hE : E < δ := by
    simpa only [Z,E,abs_of_nonneg (hTail _)] using hM
  have hE₀ : 0 ≤ E := integral_nonneg hTail
  have hBound (N : ℕ) :
      (∫ x, W x ∂(U N)) - (∫ x, Z x ∂(U N)) ≤ C.toReal * E + ∫ x, W x ∂(J N) := by
    have h₁ : Integrable (fun x => W x - Z x) (G N) := (hiG N).sub (hiZ (hiG N))
    have h₂ : Integrable (fun x => W x - Z x) (J N) := (hJ N).sub (hiZ (hJ N))
    rw [← integral_sub (hiU N) (hiZ (hiU N)), hs,integral_add_measure h₁ h₂]
    have he : Integrable (fun x => W x - Z x) P := hP.sub (hiZ hP)
    have ht := integral_mono_measure (hG N) (ae_of_all _ hTail) (he.smul_measure hC)
    simp only [integral_smul_measure,smul_eq_mul] at ht
    exact add_le_add ht (integral_mono ((hJ N).sub (hiZ (hJ N))) (hJ N)
      (fun z => sub_le_self _ (hZW z).1))
  have hpE : (∫ x, W x ∂P) - (∫ x, Z x ∂P) = E := (integral_sub hP (hiZ hP)).symm
  have hpU (N : ℕ) : 0 ≤ (∫ x, W x ∂(U N)) - (∫ x, Z x ∂(U N)) := by
    rw [← integral_sub (hiU N) (hiZ (hiU N))]
    exact integral_nonneg hTail
  have hCN : C.toReal * E + E < ε / 4 := by
    have hh : 0 < C.toReal + 1 := by positivity
    have h1 := (lt_div_iff₀ (show 0 < 4 * (C.toReal + 1) by positivity)).1 hE
    nlinarith
  obtain ⟨N₁,hN₁⟩ := Metric.tendsto_atTop.1 (htr M) (ε/4) (by positivity)
  obtain ⟨N₂,hN₂⟩ := Metric.tendsto_atTop.1 hsmall (ε/4) (by positivity)
  refine ⟨max N₁ N₂,fun N hN => ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have h2 := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg hw)] at h2
  rw [Real.dist_eq] at h1 ⊢
  have hb := hBound N
  have h0 := hpU N
  change |(∫ x, Z x ∂(U N)) - (∫ x, Z x ∂P)| < _ at h1
  rw [abs_lt] at h1 ⊢
  exact ⟨by linarith [h1.1],by linarith [h1.2]⟩

end KineticRiesz.Impl.LaneH.GibbsUltra
