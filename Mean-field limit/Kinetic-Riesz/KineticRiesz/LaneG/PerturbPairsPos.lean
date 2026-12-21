module

public import KineticRiesz.LaneG.PerturbAssemble
public import KineticRiesz.LaneG.PerturbBarrierIneq
public import KineticRiesz.LaneG.PerturbAsymp
public import KineticRiesz.LaneG.TailsPos
public import KineticRiesz.LaneG.PairOrbit

/-!
# lem:perturb provider, piece P3b: the per-orbit package for pairs when `s > 0`

Consumer: `lem_perturb`, pairs part with `0 < s` (through `assemble`, hypothesis `hOrb`).
From the two-sided tails of the isolated pair (`pairOrbit_tails_pos`, clause 3), with
`ℓ = N^{-1/s}`: the internal distance `ρ(t) = 2c(ℓ+|t|)`, the time scale `τ = ℓ`, the barrier
inequality (`barrier_ineq_pos`) and the small-time smallness conditions.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

theorem pair_norm_eq {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) (a : Fin 2) : ‖(w t a).1‖ = ‖(w t 0).1‖ := by
  rcases fin_two_cases a with rfl | rfl
  · rfl
  · rw [(pair_antisymm hw t).1, norm_neg]

theorem pair_dist_eq {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) (a b : Fin 2) (hab : a ≠ b) :
    ‖(w t a).1 - (w t b).1‖ = 2 * ‖(w t 0).1‖ := by
  have key : ‖(w t 0).1 - (w t 1).1‖ = 2 * ‖(w t 0).1‖ := by
    rw [(pair_antisymm hw t).1, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two]
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
  · exact absurd rfl hab
  · exact key
  · rw [norm_sub_rev]; exact key
  · exact absurd rfl hab

theorem rpow_neg_inv_rpow {s : ℝ} (hs : 0 < s) {N : ℕ} :
    ((N : ℝ) ^ (-1 / s)) ^ s = (N : ℝ)⁻¹ := by
  rw [← Real.rpow_mul (Nat.cast_nonneg N), show -1 / s * s = -1 by field_simp, Real.rpow_neg_one]

/-- P3b: every pair orbit with parameter in `K` carries the package `OrbitPkg`, for all large `N`. -/
theorem pairs_pos_pkg {d : ℕ} {s lam D H ρP : ℝ} (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam)
    (hD : 0 < D) (hDH : D < H) (hHs : H < 1 / s) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ Kb, 0 ≤ Kb ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ∀ w : ℝ → Config d 2, (∃ k ∈ K, IsPairOrbit s lam N k w) →
        OrbitPkg (m := 2) s lam D H ρP Kb A₀ N w := by
  have hDs : D * s < 1 := by
    have := mul_lt_mul_of_pos_right (hDH.trans hHs) hs
    rwa [one_div, inv_mul_cancel₀ hs.ne'] at this
  obtain ⟨c, Cu, hc, hev3⟩ := (pairOrbit_tails_pos hs hlam (hD.trans hDH) hHs hK hKdom).2.2
  set C' := 4 * (s + 3) * lam * c ^ (-(s + 2)) with hC'
  obtain ⟨Kb, hKb, hbar⟩ := barrier_ineq_pos hs (C' := C') (by positivity)
  refine ⟨Kb, hKb, fun A₀ hA₀ => ?_⟩
  set E := Real.exp (Kb / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have h1 := (tendsto_accelA_mul_stepH (d := d) hs hsd hD hDH hDs).eventually
    (ge_mem_nhds (show 0 < c / (8 * A₀ * E) by positivity))
  have h2 : Tendsto (fun N : ℕ => ((ρP + |Cu|) * stepH H N + |Cu| * (N : ℝ) ^ (-1 / s)) / sepB D N)
      atTop (𝓝 0) := by
    have := ((tendsto_stepH_div_sepB hDH).const_mul (ρP + |Cu|)).add
      ((tendsto_ell_div_sepB hs hDs).const_mul |Cu|)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun N => ?_
    ring
  have h2' := h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hev3.and (h1.and (h2'.and (eventually_gt_atTop 0))))
  refine ⟨N₁, fun N hN w ⟨k, hk, hw⟩ => ?_⟩
  obtain ⟨hb3, hb1, hb2, hNpos⟩ := hN₁ N hN
  have hb := hb3 k hk w hw
  set ℓ := (N : ℝ) ^ (-1 / s) with hℓdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hNr _
  have hℓs : ℓ ^ s = (N : ℝ)⁻¹ := rpow_neg_inv_rpow hs
  set T := stepH H N with hTdef
  have hT : 0 < T := stepH_pos hNpos
  have hB : 0 < sepB D N := sepB_pos hNpos
  refine ⟨fun t => 2 * c * (ℓ + |t|), ℓ, hℓ, 2 * c * ℓ, by positivity, hw.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have := abs_nonneg t
    have : 0 ≤ 2 * c * |t| := by positivity
    linarith [show 2 * c * (ℓ + |t|) = 2 * c * ℓ + 2 * c * |t| by ring]
  · intro t _ a b hab
    rw [pair_dist_eq hw t a b hab]
    have := (hb t).1
    linarith
  · intro t _
    have ht0 : 0 ≤ ℓ + |t| := by positivity
    calc t ^ 2 * Mint s lam 2 N (2 * c * (ℓ + |t|))
        = C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2)) := by
          unfold Mint
          rw [show 2 * c * (ℓ + |t|) / 2 = c * (ℓ + |t|) by ring, Real.mul_rpow hc.le ht0, hℓs,
            hC']
          push_cast
          ring
      _ ≤ _ := hbar ℓ hℓ t
  · intro t ht
    have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have htT : t ^ 2 ≤ T * |t| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hta (abs_nonneg t)
    have hacc := accelA_nonneg (d := d) (s := s) (D := D) N
    have hX : accelA d s D N * stepH H N * (8 * A₀ * E) ≤ c :=
      (le_div_iff₀ (by positivity)).1 hb1
    have h0 : 0 ≤ c * ℓ := by positivity
    calc 2 * (A₀ * accelA d s D N) * E * t ^ 2
        ≤ 2 * (A₀ * accelA d s D N) * E * (T * |t|) := by gcongr
      _ = (accelA d s D N * stepH H N * (8 * A₀ * E)) * |t| / 4 := by rw [hTdef]; ring
      _ ≤ c * |t| / 4 := by gcongr
      _ ≤ 2 * c * (ℓ + |t|) / 8 := by linarith
  · intro p hp t ht a
    have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have hX : (ρP + |Cu|) * T + |Cu| * ℓ ≤ 1 / 2 * sepB D N := (div_le_iff₀ hB).1 hb2
    have hw0 : ‖(w t a).1‖ ≤ |Cu| * (ℓ + T) := by
      rw [pair_norm_eq hw t a]
      refine (hb t).2.trans ?_
      calc Cu * (ℓ + |t|) ≤ |Cu| * (ℓ + |t|) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cu) (by positivity)
        _ ≤ |Cu| * (ℓ + T) := by gcongr
    have htp : ‖t • p‖ ≤ T * ρP := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hta hp (norm_nonneg _) hT.le
    calc ‖t • p + (w t a).1‖ ≤ ‖t • p‖ + ‖(w t a).1‖ := norm_add_le _ _
      _ ≤ T * ρP + |Cu| * (ℓ + T) := add_le_add htp hw0
      _ = (ρP + |Cu|) * T + |Cu| * ℓ := by ring
      _ ≤ sepB D N / 2 := by linarith

end KineticRiesz.Impl.LaneG.Perturb
