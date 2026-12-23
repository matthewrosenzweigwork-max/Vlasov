module

public import KineticRiesz.Impl.LaneE.X5cApriori

/-!
# th:main approximation chain, X5c.2 input: continuation induction and the density step

* `boot_induct`: the first-exit argument of source l.9400-9407 in discrete form. A strong invariant `S`
  propagates by steps of a fixed length `η`. On each step it degrades to a weak invariant `W` (continuity),
  and the weak invariant on `[0, τ]` improves back to `S` on `[0, τ]` (the stability estimates).
* `map_fst_le_densP_gen`: eq:densityP for any density `G ≤ c g` transported by a solution flow.
* `incr_le_of_disp`: increments of the approximate flow, from those of the solution and the displacement.
* `dens_step`: velocity increments `≤ P` on `[0, τ]` give the spatial density bounds of both `μ` and `f₀`
  on `[0, τ]`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- Discrete continuation (first exit with a uniform step). -/
theorem boot_induct {T' η : ℝ} (hT' : 0 ≤ T') (hη : 0 < η) (S W : ℝ → Prop)
    (hSW : ∀ t, S t → W t) (h0 : S 0)
    (hcont : ∀ τ ∈ Icc (0 : ℝ) T', S τ → ∀ t ∈ Icc (0 : ℝ) T', τ ≤ t → t ≤ τ + η → W t)
    (himp : ∀ τ ∈ Icc (0 : ℝ) T', (∀ t ∈ Icc (0 : ℝ) τ, W t) → ∀ t ∈ Icc (0 : ℝ) τ, S t) :
    ∀ t ∈ Icc (0 : ℝ) T', S t := by
  have key : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n * η) T'), S t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : t = 0 := by
        have h2 := ht.2
        simp only [Nat.cast_zero, zero_mul] at h2
        exact le_antisymm (h2.trans (min_le_left _ _)) ht.1
      rw [this]; exact h0
    | succ n ih =>
      set τ := min (n * η) T' with hτ
      have hτ0 : 0 ≤ τ := le_min (mul_nonneg n.cast_nonneg hη.le) hT'
      have hτ' : min (((n + 1 : ℕ) : ℝ) * η) T' ∈ Icc (0 : ℝ) T' :=
        ⟨le_min (mul_nonneg (Nat.cast_nonneg _) hη.le) hT', min_le_right _ _⟩
      refine himp _ hτ' fun t ht => ?_
      rcases le_or_gt t τ with htτ | htτ
      · exact hSW t (ih t ⟨ht.1, htτ⟩)
      · have htT : t ≤ T' := ht.2.trans (min_le_right _ _)
        have hτn : τ = n * η := by
          rcases min_choice (n * η) T' with h | h
          · exact h
          · exfalso; rw [← hτ] at h; linarith
        refine hcont τ ⟨hτ0, min_le_right _ _⟩ (ih τ ⟨hτ0, le_rfl⟩) t ⟨ht.1, htT⟩ htτ.le ?_
        have := ht.2.trans (min_le_left _ _)
        push_cast at this
        rw [hτn]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (T' / η)
  have hmin : min (n * η) T' = T' := min_eq_right (by rwa [div_le_iff₀ hη] at hn)
  intro t ht
  exact key n t (by rw [hmin]; exact ht)

/-- Monotonicity of `R • volume` in `R`. -/
theorem smul_vol_mono {a b : ℝ≥0} (h : a ≤ b) :
    (a : ℝ≥0∞) • (volume : Measure (Pos d)) ≤ (b : ℝ≥0∞) • volume :=
  Measure.le_iff'.2 fun A => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

/-- eq:densityP for any density `G ≤ c g` transported by the flow of a solution. -/
theorem map_fst_le_densP_gen {s : ℝ} {F : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s F T Φ) {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F Φ t).map Prod.fst)))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity F Φ t).map Prod.fst) x‖ ≤ B)
    {g G : Phase d → ℝ} {c P : ℝ} (hc : 0 ≤ c)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hGm : Measurable G) (hGg : ∀ z, G z ≤ c * g z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hP : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    (pushDensity G Φ t).map Prod.fst ≤ (densPConst g c P : ℝ≥0∞) • volume := by
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  obtain ⟨Ψ, -, hr, -⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hB hmeas
    h.field_integrable h.flow_eq t ht
  obtain ⟨-, -, -, hΨm, -⟩ :=
    LaneA.flow_inv_props hLip hB hmeas h.field_integrable h.flow_eq ht hr
  rw [LaneA.pushDensity_eq_withDensity_inv hLip hB hmeas h.field_integrable h.flow_eq ht hr hGm]
  refine map_fst_withDensity_inv_le_nnreal hc hS hGm hGg hΨm (fun y => ?_)
  have := hP (Ψ y)
  rw [hr y] at this
  rwa [norm_sub_rev]

/-- The density step of the bootstrap: increments `≤ P` on `[0, τ]` bound the spatial densities of `μ`
(`μ ≤ 2 g`) and of `f₀` (`f₀ = g` a.e.) transported by the approximate flow, on `[0, τ]`. -/
theorem dens_step {s : ℝ} {μ f₀ g : Phase d → ℝ} {T' : ℝ} {Φ' : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s μ T' Φ') {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity μ Φ' t).map Prod.fst)))
    (hB : ∀ t ∈ Icc (0 : ℝ) T', ∀ x, ‖rieszField s ((pushDensity μ Φ' t).map Prod.fst) x‖ ≤ B)
    (hgf : g =ᵐ[volume] f₀) (hgm : Measurable g) (hμm : Measurable μ) (hμg : ∀ z, μ z ≤ 2 * g z)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    {P : ℝ} {R₀ : ℝ≥0} (hR2 : densPConst g 2 P ≤ R₀) (hR1 : densPConst g 1 P ≤ R₀)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T') (hP : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P) :
    ∀ t ∈ Icc (0 : ℝ) τ, (pushDensity μ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
      (pushDensity f₀ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume := by
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) T' := ⟨ht.1, ht.2.trans hτ.2⟩
  refine ⟨(map_fst_le_densP_gen h hLip hB (by norm_num) hS hμm hμg ht' (hP t ht)).trans
    (smul_vol_mono hR2), ?_⟩
  rw [← pushDensity_congr_ae hgf]
  exact (map_fst_le_densP_gen h hLip hB (by norm_num) hS hgm (fun z => by linarith) ht'
    (hP t ht)).trans (smul_vol_mono hR1)

/-- Velocity increments of the approximate flow are those of the solution plus the displacement. -/
theorem incr_le_of_disp (a b z : Phase d) :
    ‖b.2 - z.2‖ ≤ ‖a.2 - z.2‖ + ‖a - b‖ := by
  calc ‖b.2 - z.2‖ = ‖(a.2 - z.2) + (b.2 - a.2)‖ := by congr 1; abel
    _ ≤ ‖a.2 - z.2‖ + ‖b.2 - a.2‖ := norm_add_le _ _
    _ ≤ ‖a.2 - z.2‖ + ‖a - b‖ := by
        gcongr
        rw [norm_sub_rev, ← Prod.snd_sub]
        exact norm_snd_le _

end KineticRiesz.Impl.LaneE.X5c
