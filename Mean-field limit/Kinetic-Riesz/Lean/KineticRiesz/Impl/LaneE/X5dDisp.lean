module

public import KineticRiesz.Impl.IntFlow

/-!
# th:main approximation chain, X5d.8 (part D): the sup displacement of two flows

For two integral-form flows `Φ, Φ'` of fields `F, F'` bounded by `B` on `[0, T]`, the displacement
`D(t) = sup_z ‖Φ t z - Φ' t z‖` is finite, continuous on `[0, T]`, vanishes at `0`, and satisfies
`D(t) ≤ ∫_0^t (D(u) + g(u)) du` whenever `g` bounds the field difference along the two
characteristics (source l.9255-9262 and l.9311-9320; the pattern of Lane A's `rieszCharSol_eqOn_of_le`,
generalized to two data).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open KineticRiesz.Impl.IntFlow

variable {d : ℕ}

/-- The sup displacement. -/
noncomputable def dispSup (Φ Φ' : ℝ → Phase d → Phase d) (t : ℝ) : ℝ := ⨆ z, ‖Φ t z - Φ' t z‖

section Disp

variable {T : ℝ} {F F' : ℝ → Pos d → Pos d} {Φ Φ' : ℝ → Phase d → Phase d} {B : ℝ≥0}
  (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
  (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
  (hint' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun u => ((Φ' u z).2, F' u (Φ' u z).1)) volume 0 t)
  (heq' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    Φ' t z = z + ∫ u in (0 : ℝ)..t, ((Φ' u z).2, F' u (Φ' u z).1))
  (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) (hB' : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F' t x‖ ≤ B)

include hint heq hint' heq' in
theorem disp_eq_integral (z : Phase d) {x τ : ℝ} (hx : x ∈ Icc (0 : ℝ) T)
    (hτ : τ ∈ Icc (0 : ℝ) T) :
    Φ τ z - Φ' τ z = (Φ x z - Φ' x z) + ∫ u in x..τ,
      (((Φ u z).2, F u (Φ u z).1) - ((Φ' u z).2, F' u (Φ' u z).1)) := by
  have hT : 0 ≤ T := hx.1.trans hx.2
  have h1 : ∀ y ∈ Icc (0 : ℝ) T, Φ y z - Φ' y z = ∫ u in (0 : ℝ)..y,
      (((Φ u z).2, F u (Φ u z).1) - ((Φ' u z).2, F' u (Φ' u z).1)) := fun y hy => by
    rw [heq z y hy, heq' z y hy, intervalIntegral.integral_sub (hint z y hy) (hint' z y hy)]
    abel
  have hwi : ∀ y ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun u =>
      ((Φ u z).2, F u (Φ u z).1) - ((Φ' u z).2, F' u (Φ' u z).1)) volume 0 y :=
    fun y hy => (hint z y hy).sub (hint' z y hy)
  have hxτ : IntervalIntegrable (fun u =>
      ((Φ u z).2, F u (Φ u z).1) - ((Φ' u z).2, F' u (Φ' u z).1)) volume x τ :=
    (hwi x hx).symm.trans (hwi τ hτ)
  rw [h1 τ hτ, h1 x hx, intervalIntegral.integral_add_adjacent_intervals (hwi x hx) hxτ]

include hint heq hint' heq' hB hB' in
/-- The integrand of the displacement is bounded by `max (2BT) (2B)`. -/
theorem norm_disp_integrand_le (z : Phase d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    ‖((Φ u z).2, F u (Φ u z).1) - ((Φ' u z).2, F' u (Φ' u z).1)‖ ≤
      max (2 * B * T) (2 * B) := by
  have hT : 0 ≤ T := hu.1.trans hu.2
  have hv := vel_sub hint heq hB z le_rfl hu.1 hu.2
  have hv' := vel_sub hint' heq' hB' z le_rfl hu.1 hu.2
  rw [flow_zero hint heq z hT] at hv
  rw [flow_zero hint' heq' z hT] at hv'
  have hB0 : (0 : ℝ) ≤ B := B.2
  rw [Prod.norm_def]
  refine max_le_max ?_ ?_
  · simp only [Prod.fst_sub]
    calc ‖(Φ u z).2 - (Φ' u z).2‖ = ‖((Φ u z).2 - z.2) - ((Φ' u z).2 - z.2)‖ := by
          congr 1; abel
      _ ≤ ‖(Φ u z).2 - z.2‖ + ‖(Φ' u z).2 - z.2‖ := norm_sub_le _ _
      _ ≤ B * (u - 0) + B * (u - 0) := add_le_add hv hv'
      _ ≤ 2 * B * T := by nlinarith [hu.2]
  · simp only [Prod.snd_sub]
    calc _ ≤ ‖F u (Φ u z).1‖ + ‖F' u (Φ' u z).1‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB u hu _) (hB' u hu _)
      _ = 2 * B := by ring

include hint heq hint' heq' hB hB' in
/-- Properties of the sup displacement. -/
theorem dispSup_props (hT : 0 ≤ T) :
    (∀ τ ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ τ z - Φ' τ z‖ ≤ dispSup Φ Φ' τ) ∧
    ContinuousOn (dispSup Φ Φ') (Icc 0 T) ∧ dispSup Φ Φ' 0 = 0 ∧
    (∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ dispSup Φ Φ' τ) := by
  set K₀ := max (2 * B * T) (2 * (B : ℝ)) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_of_le_right (by positivity)
  have hwK := fun z u (hu : u ∈ Icc (0 : ℝ) T) =>
    norm_disp_integrand_le hint heq hint' heq' hB hB' z hu
  have hsubI : ∀ x ∈ Icc (0 : ℝ) T, ∀ τ ∈ Icc (0 : ℝ) T, ∀ u ∈ uIoc x τ, u ∈ Icc (0 : ℝ) T :=
    fun x hx τ hτ u hu => uIcc_subset_Icc hx hτ (uIoc_subset_uIcc hu)
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hz0 : ∀ z, Φ 0 z - Φ' 0 z = 0 := fun z => by
    rw [flow_zero hint heq z hT, flow_zero hint' heq' z hT, sub_self]
  have hstep : ∀ z, ∀ x ∈ Icc (0 : ℝ) T, ∀ τ ∈ Icc (0 : ℝ) T,
      ‖Φ τ z - Φ' τ z‖ ≤ ‖Φ x z - Φ' x z‖ + K₀ * |τ - x| := fun z x hx τ hτ => by
    rw [disp_eq_integral hint heq hint' heq' z hx hτ]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u hu => hwK z u (hsubI x hx τ hτ u hu))))
  have hE : ∀ z, ∀ τ ∈ Icc (0 : ℝ) T, ‖Φ τ z - Φ' τ z‖ ≤ K₀ * T := fun z τ hτ => by
    have := hstep z 0 h0T τ hτ
    rw [hz0, norm_zero, zero_add, sub_zero, abs_of_nonneg hτ.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left hτ.2 hK₀0)
  have hbdd : ∀ τ ∈ Icc (0 : ℝ) T, BddAbove (range fun z => ‖Φ τ z - Φ' τ z‖) := fun τ hτ =>
    ⟨K₀ * T, by rintro _ ⟨z, rfl⟩; exact hE z τ hτ⟩
  have hle : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ τ z - Φ' τ z‖ ≤ dispSup Φ Φ' τ :=
    fun τ hτ z => le_ciSup (hbdd τ hτ) z
  have hlip : ∀ x ∈ Icc (0 : ℝ) T, ∀ τ ∈ Icc (0 : ℝ) T,
      dispSup Φ Φ' τ ≤ dispSup Φ Φ' x + K₀ * |τ - x| := fun x hx τ hτ =>
    ciSup_le fun z => (hstep z x hx τ hτ).trans (add_le_add (hle x hx z) le_rfl)
  refine ⟨hle, ?_, ?_, fun τ hτ => (norm_nonneg _).trans (hle τ hτ 0)⟩
  · rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / (K₀ + 1), by positivity, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    have h1 := hlip b hb a ha
    have h2 := hlip a ha b hb
    rw [abs_sub_comm] at h2
    have h3 : K₀ * |a - b| < ε := by
      calc K₀ * |a - b| ≤ K₀ * (ε / (K₀ + 1)) := mul_le_mul_of_nonneg_left hab.le hK₀0
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    rw [abs_sub_lt_iff]; constructor <;> linarith
  · refine le_antisymm (ciSup_le fun z => ?_) ((norm_nonneg _).trans (hle 0 h0T 0))
    rw [hz0, norm_zero]

include hint heq hint' heq' hB hB' in
/-- The integral inequality for the sup displacement. -/
theorem dispSup_le_integral {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {g : ℝ → ℝ}
    (hgi : IntervalIntegrable g volume 0 t)
    (hg : ∀ u ∈ Icc (0 : ℝ) t, ∀ z, ‖F u (Φ u z).1 - F' u (Φ' u z).1‖ ≤ g u) :
    dispSup Φ Φ' t ≤ ∫ u in (0 : ℝ)..t, (dispSup Φ Φ' u + g u) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨hle, hcont, -, -⟩ := dispSup_props hint heq hint' heq' hB hB' hT
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hDi : IntervalIntegrable (dispSup Φ Φ') volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]; exact hcont.mono hsub
  refine ciSup_le fun z => ?_
  rw [disp_eq_integral hint heq hint' heq' z ⟨le_rfl, hT⟩ ht]
  have hz0 : Φ 0 z - Φ' 0 z = 0 := by
    rw [flow_zero hint heq z hT, flow_zero hint' heq' z hT, sub_self]
  rw [hz0, zero_add]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun u hu => ?_) (hDi.add hgi)
  have hu' : u ∈ Icc (0 : ℝ) t := ⟨hu.1.le, hu.2⟩
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [Prod.fst_sub]
    exact ((norm_snd_le _).trans (hle u (hsub hu') z)).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans (hg u hu' z)))
  · simp only [Prod.snd_sub]
    exact (hg u hu' z).trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hle u (hsub hu') z)))

end Disp

end KineticRiesz.Impl.LaneE.X5d
