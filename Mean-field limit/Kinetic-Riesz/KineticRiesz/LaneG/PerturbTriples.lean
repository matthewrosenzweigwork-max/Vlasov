module

public import KineticRiesz.LaneG.PerturbPairsPos
public import KineticRiesz.LaneG.PerturbTriple
public import KineticRiesz.LaneG.Scaling
public import KineticRiesz.Frozen.LaneG.IsTripleOrbit

/-!
# lem:perturb provider, piece P3d: the per-orbit package for triples (`d = 1`, `0 < s < 1`)

Consumer: `lem_perturb`, triples part (through `assemble`, hypothesis `hOrb`).
A triple orbit with coupling `ε = λ/N` is the unit-coupling orbit `u(τ) = D w(ℓτ)` with
`ℓ = ε^{1/s}`, `D = (ℓ⁻¹ x, v)` (sec:triple scaling). H's `triple_asymptotics` (staged) gives
`|x_a - x_b| ≥ c(1+|τ|)` and `|v_a| ≤ Cv` for `u`, hence `ρ(t) = c(ℓ+|t|)` for `w`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling

theorem rpow_inv_rpow_self {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : (ε ^ (1 / s)) ^ s = ε := by
  rw [← Real.rpow_mul hε.le, one_div_mul_cancel hs.ne', Real.rpow_one]

/-- Scaling a group orbit of coupling `ε` to unit coupling. -/
theorem isGroupOrbit_unit {d m : ℕ} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {w : ℝ → Config d m}
    (hw : IsGroupOrbit s ε w) :
    IsGroupOrbit s 1 (fun τ => scaleMap (ε ^ (1 / s))⁻¹ 1 (w (ε ^ (1 / s) * τ))) := by
  set ℓ := ε ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hε _
  have hℓs : ℓ ^ s = ε := rpow_inv_rpow_self hs hε
  refine ⟨fun τ i j hij h => ?_, fun τ => ?_⟩
  · simp only [scaleMap] at h
    exact hw.1 (ℓ * τ) i j hij (smul_right_injective _ (inv_ne_zero hℓ.ne') h)
  · have h1 : HasDerivAt (fun τ : ℝ => ℓ * τ) ℓ τ := by
      simpa using (hasDerivAt_id τ).const_mul ℓ
    have h3 := (scaleCLM d m ℓ⁻¹ 1).hasFDerivAt.comp_hasDerivAt τ ((hw.2 (ℓ * τ)).scomp τ h1)
    refine h3.congr_deriv ?_
    have hk : ℓ⁻¹ ^ (-(s + 1)) = ℓ * ε := by
      rw [Real.inv_rpow hℓ.le, Real.rpow_neg hℓ.le, inv_inv, Real.rpow_add_one hℓ.ne', hℓs]
      ring
    rw [scaleCLM_apply]
    funext i
    simp only [scaleMap, pairField, Pi.smul_apply, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · simp only [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
    · simp only [← smul_sub, rieszForce_smul s (inv_pos.2 hℓ), ← Finset.smul_sum, smul_smul, hk,
        one_mul]

theorem exists_bound_fst {d m : ℕ} {K : Set (Config d m)} (hK : IsCompact K) :
    ∃ R, 0 ≤ R ∧ ∀ X ∈ K, ∀ a, ‖(X a).1‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  refine ⟨max R 0, le_max_right _ _, fun X hX a => ?_⟩
  exact (norm_fst_le _).trans ((norm_le_pi_norm X a).trans ((hR X hX).trans (le_max_left _ _)))

theorem tendsto_ell_lam_div_sepB {s D lam : ℝ} (hs : 0 < s) (hDs : D * s < 1) (hlam : 0 ≤ lam) :
    Tendsto (fun N : ℕ => (lam / N) ^ (1 / s) / sepB D N) atTop (𝓝 0) := by
  have := (tendsto_ell_div_sepB hs hDs).const_mul (lam ^ (1 / s))
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.div_rpow hlam hNr.le, neg_div, Real.rpow_neg hNr.le]
  ring

/-- P3d: every triple orbit with phase in `K ⊆ U` carries `OrbitPkg`, for all large `N`. -/
theorem triples_pkg {s lam D H ρP c Cv : ℝ} (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hD : 0 < D) (hDH : D < H) (hHs : H < 1 / s) (hc : 0 < c) {U : Set (Config 1 3)}
    (hU : ∀ X ∈ U, IsMeanZero X → ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u → u 0 = X →
      ∀ τ : ℝ, (∀ a b : Fin 3, a ≠ b → c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) ∧
        ∀ a : Fin 3, ‖(u τ a).2‖ ≤ Cv)
    {K : Set (Config 1 3)} (hK : IsCompact K) (hKU : K ⊆ U) (hK0 : ∀ X ∈ K, IsMeanZero X) :
    ∃ Kb, 0 ≤ Kb ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ∀ w : ℝ → Config 1 3, (∃ X ∈ K, IsTripleOrbit s lam N X w) →
        OrbitPkg (m := 3) s lam D H ρP Kb A₀ N w := by
  have hDs : D * s < 1 := by
    have := mul_lt_mul_of_pos_right (hDH.trans hHs) hs
    rwa [one_div, inv_mul_cancel₀ hs.ne'] at this
  have hsd : s < ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; exact hs1
  obtain ⟨R, hR0, hR⟩ := exists_bound_fst hK
  set C' := 6 * (s + 3) * (c / 2) ^ (-(s + 2)) with hC'
  obtain ⟨Kb, hKb, hbar⟩ := barrier_ineq_pos hs (C' := C') (by positivity)
  refine ⟨Kb, hKb, fun A₀ hA₀ => ?_⟩
  set E := Real.exp (Kb / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have h1 := (tendsto_accelA_mul_stepH (d := 1) hs hsd hD hDH hDs).eventually
    (ge_mem_nhds (show 0 < c / (16 * A₀ * E) by positivity))
  have h2 : Tendsto (fun N : ℕ => ((|ρP| + |Cv|) * stepH H N + R * (lam / N) ^ (1 / s)) / sepB D N)
      atTop (𝓝 0) := by
    have := ((tendsto_stepH_div_sepB hDH).const_mul (|ρP| + |Cv|)).add
      ((tendsto_ell_lam_div_sepB hs hDs hlam.le).const_mul R)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun N => ?_
    ring
  have h2' := h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h1.and (h2'.and (eventually_gt_atTop 0)))
  refine ⟨N₁, fun N hN w ⟨X, hX, hw⟩ => ?_⟩
  obtain ⟨hb1, hb2, hNpos⟩ := hN₁ N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hε : 0 < lam / (N : ℝ) := div_pos hlam hNr
  set ℓ := (lam / (N : ℝ)) ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hε _
  have hℓs : ℓ ^ s = lam / (N : ℝ) := rpow_inv_rpow_self hs hε
  have hu := isGroupOrbit_unit hs hε hw.1
  rw [← hℓdef] at hu
  have hw0 := hw.2
  rw [← hℓdef] at hw0
  have hu0 : (fun τ => scaleMap ℓ⁻¹ 1 (w (ℓ * τ))) 0 = X := by
    funext a
    simp only [mul_zero, hw0, scaleMap, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
  have hb := hU X (hKU hX) (hK0 X hX) _ hu hu0
  have hℓt : ∀ t, ℓ * (t / ℓ) = t := fun t => by field_simp
  have hpos : ∀ t a, (w t a).1 = ℓ • ((fun τ => scaleMap ℓ⁻¹ 1 (w (ℓ * τ))) (t / ℓ) a).1 :=
    fun t a => by simp only [scaleMap, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, hℓt]
  have hvel : ∀ t a, (w t a).2 = ((fun τ => scaleMap ℓ⁻¹ 1 (w (ℓ * τ))) (t / ℓ) a).2 :=
    fun t a => by simp only [scaleMap, one_smul, hℓt]
  have hT : 0 < stepH H N := stepH_pos hNpos
  have hB : 0 < sepB D N := sepB_pos hNpos
  refine ⟨fun t => c * (ℓ + |t|), ℓ, hℓ, c * ℓ, by positivity, hw.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have : 0 ≤ c * |t| := by positivity
    linarith [show c * (ℓ + |t|) = c * ℓ + c * |t| by ring]
  · intro t _ a b hab
    rw [hpos t a, hpos t b, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
    have h := (hb (t / ℓ)).1 a b hab
    calc c * (ℓ + |t|) = ℓ * (c * (1 + |t / ℓ|)) := by
          rw [abs_div, abs_of_pos hℓ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hℓ.le
  · intro t _
    have ht0 : 0 ≤ ℓ + |t| := by positivity
    calc t ^ 2 * Mint s lam 3 N (c * (ℓ + |t|))
        = C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2)) := by
          unfold Mint
          rw [show c * (ℓ + |t|) / 2 = c / 2 * (ℓ + |t|) by ring,
            Real.mul_rpow (by positivity) ht0, hℓs, hC']
          push_cast
          ring
      _ ≤ _ := hbar ℓ hℓ t
  · intro t ht
    have hta : |t| ≤ stepH H N := abs_le.2 ⟨ht.1, ht.2⟩
    have htT : t ^ 2 ≤ stepH H N * |t| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hta (abs_nonneg t)
    have hacc := accelA_nonneg (d := 1) (s := s) (D := D) N
    have hX : accelA 1 s D N * stepH H N * (16 * A₀ * E) ≤ c :=
      (le_div_iff₀ (by positivity)).1 hb1
    have h0 : 0 ≤ c * ℓ := by positivity
    calc 2 * (A₀ * accelA 1 s D N) * E * t ^ 2
        ≤ 2 * (A₀ * accelA 1 s D N) * E * (stepH H N * |t|) := by gcongr
      _ = (accelA 1 s D N * stepH H N * (16 * A₀ * E)) * |t| / 8 := by ring
      _ ≤ c * |t| / 8 := by gcongr
      _ ≤ c * (ℓ + |t|) / 8 := by linarith
  · intro p hp t ht a
    have hta : |t| ≤ stepH H N := abs_le.2 ⟨ht.1, ht.2⟩
    have hMV := (convex_univ (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (w t a).1) (f' := fun t => (w t a).2) (C := |Cv|)
      (fun x _ => (hasDerivWithinAt_pi.1 ((hw.1.2 x).hasDerivWithinAt (s := univ)) a).fst)
      (fun x _ => by rw [hvel x a]; exact ((hb (x / ℓ)).2 a).trans (le_abs_self Cv))
      (mem_univ 0) (mem_univ t)
    have hw0a : ‖(w 0 a).1‖ ≤ ℓ * R := by
      rw [hw0, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
      exact mul_le_mul_of_nonneg_left (hR X hX a) hℓ.le
    have hwt : ‖(w t a).1‖ ≤ ℓ * R + |Cv| * stepH H N := by
      have h1 : ‖(w t a).1‖ ≤ ‖(w 0 a).1‖ + ‖(w t a).1 - (w 0 a).1‖ := by
        have := norm_add_le (w 0 a).1 ((w t a).1 - (w 0 a).1)
        rwa [add_sub_cancel] at this
      have h2 : |Cv| * ‖t - 0‖ ≤ |Cv| * stepH H N := by
        rw [sub_zero, Real.norm_eq_abs]; gcongr
      linarith
    have hX : (|ρP| + |Cv|) * stepH H N + R * ℓ ≤ 1 / 2 * sepB D N := (div_le_iff₀ hB).1 hb2
    have htp : ‖t • p‖ ≤ stepH H N * |ρP| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hta (hp.trans (le_abs_self _)) (norm_nonneg _) hT.le
    calc ‖t • p + (w t a).1‖ ≤ ‖t • p‖ + ‖(w t a).1‖ := norm_add_le _ _
      _ ≤ stepH H N * |ρP| + (ℓ * R + |Cv| * stepH H N) := add_le_add htp hwt
      _ = (|ρP| + |Cv|) * stepH H N + R * ℓ := by ring
      _ ≤ sepB D N / 2 := by linarith

end KineticRiesz.Impl.LaneG.Perturb
