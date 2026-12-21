module

public import KineticRiesz.Impl.LaneE.X5dLipV

/-!
# th:main approximation chain, X5c.2 input: free extension of an integral flow

An integral-form flow `Φ` of a field `F` on `[0, T']` extends to `[0, T]` (`T' ≤ T`) by switching the
field off after `T'` (free transport). The extension keeps the Lipschitz constant and the bound, and
agrees with `Φ` on `[0, T']`. Consequences: Lane B's `density_gap` and X5d.6 (`abs_slice_sub_le_lipV`)
hold with constants chosen at horizon `T` for every horizon `T' ≤ T` (`density_gap_unif`,
`abs_slice_sub_le_lipV_unif`). This is used to make the X5c.2 bootstrap uniform in the horizon.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- The field switched off after `T'`. -/
noncomputable def extF (F : ℝ → Pos d → Pos d) (T' : ℝ) (t : ℝ) : Pos d → Pos d :=
  if t ≤ T' then F t else fun _ => 0

/-- The flow continued by free transport after `T'`. -/
noncomputable def extΦ (Φ : ℝ → Phase d → Phase d) (T' : ℝ) (t : ℝ) (z : Phase d) : Phase d :=
  if t ≤ T' then Φ t z else ((Φ T' z).1 + (t - T') • (Φ T' z).2, (Φ T' z).2)

theorem extF_of_le {F : ℝ → Pos d → Pos d} {T' t : ℝ} (h : t ≤ T') : extF F T' t = F t := by
  unfold extF; simp only [h, ↓reduceIte]

theorem extΦ_of_le {Φ : ℝ → Phase d → Phase d} {T' t : ℝ} (h : t ≤ T') : extΦ Φ T' t = Φ t := by
  funext z; unfold extΦ; simp only [h, ↓reduceIte]

section Ext

variable {T T' : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}

theorem lipschitzWith_extF (hLip : ∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (F t)) :
    ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (extF F T' t) := by
  intro t ht
  unfold extF
  split_ifs with h
  · exact hLip t ⟨ht.1, h⟩
  · exact (LipschitzWith.const (0 : Pos d)).weaken bot_le

theorem norm_extF_le (hB : ∀ t ∈ Icc (0 : ℝ) T', ∀ x, ‖F t x‖ ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖extF F T' t x‖ ≤ B := by
  intro t ht x
  unfold extF
  split_ifs with h
  · exact hB t ⟨ht.1, h⟩ x
  · simp

/-- The extended integrand agrees with the original one on `(0, T']`. -/
theorem ext_integrand_eq (z : Phase d) {u : ℝ} (hu : u ≤ T') :
    ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1) = ((Φ u z).2, F u (Φ u z).1) := by
  rw [extΦ_of_le hu, extF_of_le hu]

/-- After `T'` the extended integrand is constant. -/
theorem ext_integrand_eq_of_lt (z : Phase d) {u : ℝ} (hu : T' < u) :
    ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1) = ((Φ T' z).2, (0 : Pos d)) := by
  unfold extΦ extF
  simp only [not_le.2 hu, ↓reduceIte]

variable (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T',
    IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
  (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T', Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))

include hint in
theorem ext_int_le (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T') :
    IntervalIntegrable (fun u => ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1)) volume 0 t := by
  refine (hint z t ht).congr (fun u hu => ?_)
  rw [uIoc_of_le ht.1] at hu
  exact (ext_integrand_eq z (hu.2.trans ht.2)).symm

theorem ext_int_tail (z : Phase d) {t : ℝ} (ht : T' ≤ t) :
    IntervalIntegrable (fun u => ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1)) volume T' t := by
  refine (intervalIntegrable_const (c := ((Φ T' z).2, (0 : Pos d)))).congr (fun u hu => ?_)
  rw [uIoc_of_le ht] at hu
  exact (ext_integrand_eq_of_lt z hu.1).symm

include hint in
theorem ext_hint (hT' : 0 ≤ T') :
    ∀ z, ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable
      (fun u => ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1)) volume 0 t := by
  intro z t ht
  rcases le_total t T' with h | h
  · exact ext_int_le hint z ⟨ht.1, h⟩
  · exact (ext_int_le hint z ⟨hT', le_rfl⟩).trans (ext_int_tail z h)

include hint heq in
theorem ext_heq (hT' : 0 ≤ T') :
    ∀ z, ∀ t ∈ Icc (0 : ℝ) T, extΦ Φ T' t z =
      z + ∫ u in (0 : ℝ)..t, ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1) := by
  intro z t ht
  have hcongr : ∀ τ ∈ Icc (0 : ℝ) T', (∫ u in (0 : ℝ)..τ,
      ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1)) =
      ∫ u in (0 : ℝ)..τ, ((Φ u z).2, F u (Φ u z).1) := fun τ hτ => by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le hτ.1] at hu
    exact ext_integrand_eq z (hu.2.trans hτ.2)
  rcases le_or_gt t T' with h | h
  · rw [extΦ_of_le h, hcongr t ⟨ht.1, h⟩]; exact heq z t ⟨ht.1, h⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (ext_int_le hint z ⟨hT', le_rfl⟩)
      (ext_int_tail z h.le), hcongr T' ⟨hT', le_rfl⟩]
    have htail : (∫ u in T'..t, ((extΦ Φ T' u z).2, extF F T' u (extΦ Φ T' u z).1)) =
        ∫ _ in T'..t, ((Φ T' z).2, (0 : Pos d)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
      rw [uIoc_of_le h.le] at hu
      exact ext_integrand_eq_of_lt z hu.1
    rw [htail, intervalIntegral.integral_const]
    have hΦ := heq z T' ⟨hT', le_rfl⟩
    have hI : (∫ u in (0 : ℝ)..T', ((Φ u z).2, F u (Φ u z).1)) = Φ T' z - z := by
      rw [hΦ]; abel
    rw [hI]
    unfold extΦ
    simp only [not_le.2 h, ↓reduceIte]
    ext <;> simp
    ring

end Ext

/-- Lane B's `density_gap` with the constant of horizon `T`, for every horizon `T' ≤ T`. -/
theorem density_gap_unif {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ, ∀ T' : ℝ, T' ≤ T → ∀ (F F' : ℝ → Pos d → Pos d) (Φ Φ' : ℝ → Phase d → Phase d),
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (F t)) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ x, ‖F t x‖ ≤ B) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T',
        IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T', Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (F' t)) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ x, ‖F' t x‖ ≤ B) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T',
        IntervalIntegrable (fun u => ((Φ' u z).2, F' u (Φ' u z).1)) volume 0 t) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T',
        Φ' t z = z + ∫ u in (0 : ℝ)..t, ((Φ' u z).2, F' u (Φ' u z).1)) →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ Ψ Ψ' : Phase d → Phase d,
        Function.RightInverse Ψ (Φ t) → Function.RightInverse Ψ' (Φ' t) →
        ∀ D : ℝ, D ≤ 1 → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) →
        ∀ x : Pos d, |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ' (x, v))| ≤ C * D := by
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.IntFlow.density_gap hf₀ hgf hsup hlipg T L B
  refine ⟨C, fun T' hT'T F F' Φ Φ' hLip hB hint heq hLip' hB' hint' heq' t ht Ψ Ψ' hΨ hΨ' D hD1
    hD x => ?_⟩
  have hT' : 0 ≤ T' := ht.1.trans ht.2
  have e1 : extΦ Φ T' t = Φ t := extΦ_of_le ht.2
  have e2 : extΦ Φ' T' t = Φ' t := extΦ_of_le ht.2
  exact hC (extF F T') (extF F' T') (extΦ Φ T') (extΦ Φ' T') (lipschitzWith_extF hLip)
    (norm_extF_le hB) (ext_hint hint hT') (ext_heq hint heq hT') (lipschitzWith_extF hLip')
    (norm_extF_le hB') (ext_hint hint' hT') (ext_heq hint' heq' hT') t ⟨ht.1, ht.2.trans hT'T⟩
    Ψ Ψ' (by rw [e1]; exact hΨ) (by rw [e2]; exact hΨ') D hD1 (by rw [e1, e2]; exact hD) x

/-- X5d.6 (`abs_slice_sub_le_lipV`) with the constant of horizon `T`, at any horizon `T' ≤ T`. -/
theorem abs_slice_sub_le_lipV_unif {g f₀ : Phase d → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z)
    (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    {T T' : ℝ} (hT'T : T' ≤ T) {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T', ∀ x, ‖F t x‖ ≤ B)
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T',
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T', Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T') {Ψ : Phase d → Phase d}
    (hΨ : Function.RightInverse Ψ (Φ t)) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) :
    |(∫ v, g (Ψ (x, v))) - ∫ v, g (Ψ (x', v))| ≤ X5d.lipVConst g L B T * ‖x - x'‖ := by
  have hT' : 0 ≤ T' := ht.1.trans ht.2
  have e1 : extΦ Φ T' t = Φ t := extΦ_of_le ht.2
  exact X5d.abs_slice_sub_le_lipV hf₀ hgf hsup hlipg (lipschitzWith_extF hLip) (norm_extF_le hB)
    (ext_hint hint hT') (ext_heq hint heq hT') ⟨ht.1, ht.2.trans hT'T⟩ (by rw [e1]; exact hΨ) hxx

end KineticRiesz.Impl.LaneE.X5c
