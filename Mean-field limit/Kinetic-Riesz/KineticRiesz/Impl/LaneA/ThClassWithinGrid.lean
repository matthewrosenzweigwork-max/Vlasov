module

public import KineticRiesz.Impl.LaneA.ThClassWithinCoef
public import KineticRiesz.Impl.LaneA.ThClassDiff

/-!
# th:class TC-18b/c piece 4b-2 (author A): the within-grid interaction (source l.4780-4821)

- Rotation algebra: `rot_comp` (`O_a O_b = O_{a+b}`), `rot_gridAngle_add`, `rieszForce_rot` (equivariance),
  and `within_rotate_back`: the force of grid `i` on its own particle `(i,α)`, rotated back by `O_{-α}`, is
  `∑_{β ≠ 0} K_s(Z_α - O_β Z_{α+β})`.
- Geometry: `(2δ/π) r ≤ |X - O_{±β} X|` for radii `≥ δ`, with `r = |β̃|` the shortest-representative angle
  (source: "the lengths of `P, P'` are bounded above and below"); `2π |β|_∞ / M ≤ r`.
- `within_grid_le`: for `|y|_{ρ,1} ≤ ε`,
  `|∑_{β ≠ 0} (K_s(X + y(γ) - O_β(X + y(γ+β))) - K_s(X - O_β X))|_{ρ,0} ≤ C (1 + log M) M^{s + (q-s)_+} |y|_{ρ,2}`,
  pairing `β` with `-β` (`exists_anorm_within_pair_le`, TC-18a `tc18a_diff`) and summing with `grid_sum_le`.
  Multiplied by `N⁻¹` and with `N ≳ n m^q`, `M ≍ m`, this is the `ε_n² Y₂` term of eq:forcebound (piece 5).
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KineticRiesz.Impl.LaneA.ThClassWithinGrid

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
  KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassDiff
  KineticRiesz.Impl.LaneA.ThClassWithin

variable {d q : ℕ}

/-! ### 1. Rotation algebra -/

theorem rot_comp (hq : 2 * q ≤ d) (a b : Fin q → ℝ) (x : Pos d) :
    planeRotation q hq a (planeRotation q hq b x) = planeRotation q hq (a + b) x := by
  ext c
  by_cases hc : 2 * q ≤ c.val
  · rw [planeRotation_rest q hq _ _ c hc, planeRotation_rest q hq _ _ c hc, planeRotation_rest q hq _ _ c hc]
  · replace hc : c.val < 2 * q := not_le.1 hc
    obtain ⟨j, hj | hj⟩ : ∃ j : Fin q, c = ⟨2 * j.val, by have := j.isLt; omega⟩ ∨
        c = ⟨2 * j.val + 1, by have := j.isLt; omega⟩ := by
      refine ⟨⟨c.val / 2, by omega⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one c.val with h | h
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    · rw [hj]
      simp only [planeRotation_even, planeRotation_odd, Pi.add_apply, Real.cos_add, Real.sin_add]
      ring
    · rw [hj]
      simp only [planeRotation_even, planeRotation_odd, Pi.add_apply, Real.cos_add, Real.sin_add]
      ring

theorem rot_zero (hq : 2 * q ≤ d) (x : Pos d) : planeRotation q hq 0 x = x := by
  ext c
  simp only [planeRotation, Pi.zero_apply, Real.cos_zero, Real.sin_zero, PiLp.toLp_apply]
  split_ifs <;> ring

theorem rot_neg_rot (hq : 2 * q ≤ d) (a : Fin q → ℝ) (x : Pos d) :
    planeRotation q hq (-a) (planeRotation q hq a x) = x := by
  rw [rot_comp, neg_add_cancel, rot_zero]

theorem rot_add_vec (hq : 2 * q ≤ d) (a : Fin q → ℝ) (x y : Pos d) :
    planeRotation q hq a (x + y) = planeRotation q hq a x + planeRotation q hq a y :=
  map_add (rotCLM q hq a) x y

theorem rot_sub_vec (hq : 2 * q ≤ d) (a : Fin q → ℝ) (x y : Pos d) :
    planeRotation q hq a (x - y) = planeRotation q hq a x - planeRotation q hq a y :=
  map_sub (rotCLM q hq a) x y

theorem rot_gridAngle_add (hq : 2 * q ≤ d) {S : Fin q → ℕ} (γ β : GridIdx S) :
    planeRotation q hq (gridAngle (γ + β)) = planeRotation q hq (gridAngle γ + gridAngle β) := by
  have key : ∀ l, ∃ t : ℕ, gridAngle γ l + gridAngle β l = gridAngle (γ + β) l + t * (2 * Real.pi) := by
    intro l
    have hlt := (γ l).isLt
    have hn : (S l : ℝ) ≠ 0 := by exact_mod_cast (show S l ≠ 0 by omega)
    refine ⟨((γ l : ℕ) + (β l : ℕ)) / S l, ?_⟩
    have hmod := Nat.mod_add_div ((γ l : ℕ) + (β l : ℕ)) (S l)
    have hval : ((γ + β) l : ℕ) = ((γ l : ℕ) + (β l : ℕ)) % S l := by
      simp only [Pi.add_apply, Fin.val_add]
    simp only [gridAngle, hval]
    have hc : ((((γ l : ℕ) + (β l : ℕ)) % S l : ℕ) : ℝ) + (S l : ℝ) * ((((γ l : ℕ) + (β l : ℕ)) / S l : ℕ) : ℝ) =
        ((γ l : ℕ) : ℝ) + ((β l : ℕ) : ℝ) := by exact_mod_cast hmod
    rw [show 2 * Real.pi * ((γ l : ℕ) : ℝ) / (S l : ℝ) + 2 * Real.pi * ((β l : ℕ) : ℝ) / (S l : ℝ) =
      2 * Real.pi * (((γ l : ℕ) : ℝ) + ((β l : ℕ) : ℝ)) / (S l : ℝ) by ring, ← hc]
    field_simp
  refine planeRotation_congr q hq (fun l => ?_) (fun l => ?_)
  · obtain ⟨t, ht⟩ := key l
    rw [Pi.add_apply, ht, Real.cos_add_nat_mul_two_pi]
  · obtain ⟨t, ht⟩ := key l
    rw [Pi.add_apply, ht, Real.sin_add_nat_mul_two_pi]

theorem rieszForce_rot (hq : 2 * q ≤ d) (s : ℝ) (a : Fin q → ℝ) (z : Pos d) :
    rieszForce s (planeRotation q hq a z) = planeRotation q hq a (rieszForce s z) := by
  unfold rieszForce
  rw [norm_planeRotation]
  exact ((rotCLM q hq a).map_smul _ z).symm

theorem rot_sum (hq : 2 * q ≤ d) (a : Fin q → ℝ) {ι : Type*} (t : Finset ι) (f : ι → Pos d) :
    planeRotation q hq a (∑ i ∈ t, f i) = ∑ i ∈ t, planeRotation q hq a (f i) :=
  map_sum (rotCLM q hq a) f t

/-! ### 2. Reindexing the within-grid force -/

theorem mem_nzIdx_iff {S : Fin q → ℕ} [∀ l, NeZero (S l)] (β : GridIdx S) :
    β ∈ nzIdx S ↔ β ≠ 0 := by
  simp only [nzIdx, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩ h
    apply hl
    rw [h]
    simp
  · intro h
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (funext fun l => Fin.ext (by simp [hc l]))

/-- The force of grid `i` on its own particle `(i,α)` at positions `O_{α'} Z_{α'}`, rotated back by
`O_{-α}`, equals `∑_{β ≠ 0} K_s(Z_α - O_β Z_{α+β})`. -/
theorem within_rotate_back (hq : 2 * q ≤ d) (s : ℝ) {S : Fin q → ℕ} (hS : ∀ l, 0 < S l)
    (Z : GridIdx S → Pos d) (α : GridIdx S) :
    planeRotation q hq (-gridAngle α) (∑ α' ∈ univ.erase α,
        rieszForce s (planeRotation q hq (gridAngle α) (Z α) - planeRotation q hq (gridAngle α') (Z α'))) =
      ∑ β ∈ nzIdx S, rieszForce s (Z α - planeRotation q hq (gridAngle β) (Z (α + β))) := by
  have : ∀ l, NeZero (S l) := fun l => ⟨(hS l).ne'⟩
  rw [rot_sum]
  symm
  refine Finset.sum_nbij' (fun β => α + β) (fun α' => α' - α) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_nzIdx_iff] at hβ
    rw [mem_erase]
    exact ⟨fun h => hβ (by simpa using h), mem_univ _⟩
  · intro α' hα'
    rw [mem_erase] at hα'
    rw [mem_nzIdx_iff]
    exact fun h => hα'.1 (sub_eq_zero.1 h)
  · intro β _
    simp
  · intro α' _
    simp
  · intro β _
    rw [← rieszForce_rot, rot_sub_vec, rot_neg_rot, rot_gridAngle_add, ← rot_comp, rot_neg_rot]

/-! ### 3. Geometry of a nonzero offset -/

/-- `(2δ/π) |θ̃_l| ≤ |X - O_θ X|` whenever `cos θ_l = cos θ̃_l`. -/
theorem abs_angle_le_norm_sub_rot (hq : 2 * q ≤ d) {S : Fin q → ℕ} (α : GridIdx S) {δ : ℝ} (hδ : 0 < δ)
    (X : Pos d) (hX : ∀ l, δ ≤ planeRadius q hq l X) (θ : Fin q → ℝ)
    (hθ : ∀ l, Real.cos (θ l) = Real.cos (gridAngle α l)) (l : Fin q) :
    2 * δ / Real.pi * |2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)| ≤ ‖X - planeRotation q hq θ X‖ := by
  set t : ℝ := 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ) with ht
  have hpi := Real.pi_pos
  have h1 := norm_sub_rot_sq q hq θ X
  have hnn : ∀ j ∈ univ, 0 ≤ (1 - Real.cos (θ j)) * rsq q hq j X := fun j _ =>
    mul_nonneg (by linarith [Real.cos_le_one (θ j)]) (rsq_nonneg q hq j X)
  have hsingle := Finset.single_le_sum hnn (mem_univ l)
  have hcos : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos (θ l) := by
    rw [hθ l, cos_gridAngle_eq]
    exact one_sub_cos_ge (abs_shortRep_angle_le α l)
  have hr : δ ^ 2 ≤ rsq q hq l X := by
    rw [rsq_eq_planeRadius_sq]; exact pow_le_pow_left₀ hδ.le (hX l) 2
  have h2 : (2 * δ / Real.pi * |t|) ^ 2 ≤ ‖X - planeRotation q hq θ X‖ ^ 2 := by
    have e : (2 * δ / Real.pi * |t|) ^ 2 = 2 * (2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2) := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e, h1]
    have h3 : 2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2 ≤ (1 - Real.cos (θ l)) * rsq q hq l X := by
      exact mul_le_mul hcos hr (by positivity) (by linarith [Real.cos_le_one (θ l)])
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2

/-- With `r = |β̃|_∞`: `(2δ/π) r ≤ |X - O_{±β} X|`. -/
theorem r_le_norm_sub_rot (hq : 2 * q ≤ d) {S : Fin q → ℕ} (α : GridIdx S) {δ : ℝ} (hδ : 0 < δ)
    (X : Pos d) (hX : ∀ l, δ ≤ planeRadius q hq l X) :
    2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ ≤
        ‖X - planeRotation q hq (gridAngle α) X‖ ∧
      2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ ≤
        ‖X - planeRotation q hq (-gridAngle α) X‖ := by
  have hpi := Real.pi_pos
  have hc : 0 < 2 * δ / Real.pi := by positivity
  have key : ∀ θ : Fin q → ℝ, (∀ l, Real.cos (θ l) = Real.cos (gridAngle α l)) →
      2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ ≤
        ‖X - planeRotation q hq θ X‖ := by
    intro θ hθ
    rw [← le_div_iff₀' hc]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rw [Real.norm_eq_abs, le_div_iff₀' hc]
    exact abs_angle_le_norm_sub_rot hq α hδ X hX θ hθ l
  exact ⟨key _ fun l => rfl, key _ fun l => by rw [Pi.neg_apply, Real.cos_neg]⟩

/-- `2π |β|_∞ / M ≤ r` and hence `r^{-s} ≤ (2π)^{-s} M^s |β|_∞^{-s}` on the nonzero offsets. -/
theorem r_rpow_le (hq1 : 1 ≤ q) {s : ℝ} (hs : 0 ≤ s) {S : Fin q → ℕ} {M : ℕ} (hM : ∀ l, S l ≤ M)
    (hpos : ∀ l, 0 < S l) {β : GridIdx S} (hβ : β ∈ nzIdx S) :
    0 < ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ∧
      ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ^ (-s) ≤
        (2 * Real.pi) ^ (-s) * (M : ℝ) ^ s * ((supAbs (repVec β) : ℕ) : ℝ) ^ (-s) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin q)) univ_nonempty
    (fun ℓ => (repVec β ℓ).natAbs)
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < S ℓ := by exact_mod_cast hpos ℓ
  have hnM : (S ℓ : ℝ) ≤ M := by exact_mod_cast hM ℓ
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hn hnM
  set K : ℝ := ((supAbs (repVec β) : ℕ) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast one_le_supAbs hβ
  have hKe : K = |(shortRep (β ℓ) : ℝ)| := by
    have e : supAbs (repVec β) = (shortRep (β ℓ)).natAbs := hℓ
    rw [hK, e, Nat.cast_natAbs, Int.cast_abs]
  set r : ℝ := ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ with hr
  have hlow : 2 * Real.pi * K / M ≤ r := by
    refine le_trans ?_ (norm_le_pi_norm (fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)) ℓ)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos hn, ← hKe]
    exact div_le_div_of_nonneg_left (by positivity) hn hnM
  have hb : 0 < 2 * Real.pi * K / M := by positivity
  refine ⟨hb.trans_le hlow, ?_⟩
  refine (Real.rpow_le_rpow_of_nonpos hb hlow (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) hM0.le, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg hM0.le, div_inv_eq_mul]
  ring

/-! ### 4. Pairing `β` with `-β` -/

theorem add_gridNeg {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (γ β : GridIdx S) : γ + gridNeg β = γ - β := by
  funext l
  have hlt := (β l).isLt
  have hS0 := hS l
  ext
  simp only [Pi.add_apply, Pi.sub_apply, Fin.val_add, Fin.val_sub, gridNeg]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm]

theorem gridNeg_mem_nzIdx {S : Fin q → ℕ} {β : GridIdx S} (hβ : β ∈ nzIdx S) : gridNeg β ∈ nzIdx S := by
  simp only [nzIdx, mem_filter, mem_univ, true_and] at hβ ⊢
  obtain ⟨ℓ, hℓ⟩ := hβ
  exact ⟨ℓ, fun h => hℓ ((gridNeg_val_eq_zero β ℓ).1 h)⟩

theorem sum_nzIdx_pair {S : Fin q → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (f : GridIdx S → E) :
    ∑ β ∈ nzIdx S, f β = (1 / 2 : ℝ) • ∑ β ∈ nzIdx S, (f β + f (gridNeg β)) := by
  have h : ∑ β ∈ nzIdx S, f (gridNeg β) = ∑ β ∈ nzIdx S, f β :=
    Finset.sum_nbij' gridNeg gridNeg (fun β hβ => gridNeg_mem_nzIdx hβ) (fun β hβ => gridNeg_mem_nzIdx hβ)
      (fun β _ => gridNeg_gridNeg β) (fun β _ => gridNeg_gridNeg β) (fun β _ => rfl)
  rw [sum_add_distrib, h, ← two_smul ℝ, smul_smul]
  norm_num

/-! ### 5. The within-grid bound -/

/-- **Within-grid part of eq:forcebound (l.4780-4821).** On a compact set with radii `≥ δ`, for a grid with sides
`≤ M` and `|y|_{ρ,1} ≤ ε`:
`|∑_{β ≠ 0} (K_s(X + y(γ) - O_β(X + y(γ+β))) - K_s(X - O_β X))|_{ρ,0} ≤ C (1 + log M) M^{s+(q-s)_+} |y|_{ρ,2}`. -/
theorem within_grid_le (hq : 2 * q ≤ d) (hq1 : 1 ≤ q) (s : ℝ) (hs : 0 ≤ s) (K : Set (Pos d))
    (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (S : Fin q → ℕ) (M : ℕ), (∀ l, 0 < S l) → (∀ l, S l ≤ M) →
      ∀ X ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → ∀ ρ : ℝ, 0 ≤ ρ → ∀ y : GridIdx S → Pos d,
      anorm ρ 1 y ≤ ε →
      anorm ρ 0 (fun γ => ∑ β ∈ nzIdx S,
          (rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
            rieszForce s (X - planeRotation q hq (gridAngle β) X))) ≤
        C * (1 + Real.log M) * (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) * anorm ρ 2 y := by
  have hd : 0 < d := by omega
  have hpi := Real.pi_pos
  obtain ⟨R1, hR1⟩ := hK.isBounded.exists_norm_le
  set R0 : ℝ := max R1 0 with hR0
  have hR00 : 0 ≤ R0 := le_max_right _ _
  set c₀ : ℝ := 2 * δ / Real.pi with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨Cw, ε₀, hCw, hε₀, hpair⟩ := exists_anorm_within_pair_le s hs hq hd hc₀0
  obtain ⟨C18, hC18, h18⟩ := tc18a_diff d q hq (by omega)
  set L : ℝ := 2 * q * 3 ^ (q - 1) with hL
  have hL0 : 0 ≤ L := by positivity
  set A : ℝ := Cw * C18 * (R0 + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 / 2 * A * ((2 * Real.pi) ^ (-s) * L), ε₀ / C18, by positivity, div_pos hε₀ hC18, ?_⟩
  intro S M hS hM X hX hXδ ρ hρ y hy
  have hM0 : (0 : ℝ) < M := by
    have := hM ⟨0, hq1⟩; have := hS ⟨0, hq1⟩
    exact_mod_cast (show 0 < M by omega)
  have hXR : ‖X‖ ≤ R0 := (hR1 X hX).trans (le_max_left _ _)
  set a1 : ℝ := anorm ρ 1 y with ha1
  set a2 : ℝ := anorm ρ 2 y with ha2
  have ha12 : a1 ≤ a2 := anorm_mono ρ (by norm_num) y
  have ha10 : 0 ≤ a1 := anorm_nonneg _ _ _
  set T : GridIdx S → GridIdx S → Pos d := fun β γ =>
    rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
      rieszForce s (X - planeRotation q hq (gridAngle β) X) with hT
  -- per-offset pair bound
  have hper : ∀ β ∈ nzIdx S, anorm ρ 0 (fun γ => T β γ + T (gridNeg β) γ) ≤
      A * ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ^ (-s) * a2 := by
    intro β hβ
    set r : ℝ := ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ with hr
    have hr0 : 0 < r := (r_rpow_le hq1 hs hM hS hβ).1
    obtain ⟨hp, hp'⟩ := r_le_norm_sub_rot hq β hδ X hXδ
    have hrl : ∀ l, |tang β l| ≤ r := fun l => by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)) l
    have hpp : ‖(X - planeRotation q hq (gridAngle β) X) + (X - planeRotation q hq (-gridAngle β) X)‖ ≤
        r ^ 2 * R0 := by
      have h := norm_sub2Rot_le q hq β hrl X
      rw [sub2Rot_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_left hXR (sq_nonneg r))
    obtain ⟨hDp, hDm, hDD⟩ := h18 S hS β ρ hρ y
    have hDp' : anorm ρ 0 (fun γ => y γ - planeRotation q hq (gridAngle β) (y (γ + β))) ≤
        r * (C18 * a1) := by
      have h : anorm ρ 0 (fun γ => y γ - planeRotation q hq (gridAngle β) (y (γ + β))) ≤ C18 * r * a1 := hDp
      linarith
    have hDm' : anorm ρ 0 (fun γ => y γ - planeRotation q hq (-gridAngle β) (y (γ - β))) ≤
        r * (C18 * a1) := by
      have h : anorm ρ 0 (fun γ => y γ - planeRotation q hq (-gridAngle β) (y (γ - β))) ≤ C18 * r * a1 := hDm
      linarith
    have hDD' : anorm ρ 0 (fun γ => (y γ - planeRotation q hq (gridAngle β) (y (γ + β))) +
        (y γ - planeRotation q hq (-gridAngle β) (y (γ - β)))) ≤ C18 * r ^ 2 * a2 := hDD
    have hMe : C18 * a1 ≤ ε₀ := by
      have := mul_le_mul_of_nonneg_left hy hC18.le
      rwa [mul_div_cancel₀ _ hC18.ne'] at this
    have hb := hpair hS hρ (X - planeRotation q hq (gridAngle β) X) (X - planeRotation q hq (-gridAngle β) X)
      (fun γ => y γ - planeRotation q hq (gridAngle β) (y (γ + β)))
      (fun γ => y γ - planeRotation q hq (-gridAngle β) (y (γ - β))) r (C18 * a1) R0 hr0 hp hp' hpp
      hDp' hDm' hMe
    have hfun : (fun γ => T β γ + T (gridNeg β) γ) = fun γ =>
        (rieszForce s ((X - planeRotation q hq (gridAngle β) X) +
            (y γ - planeRotation q hq (gridAngle β) (y (γ + β)))) -
          rieszForce s (X - planeRotation q hq (gridAngle β) X)) +
        (rieszForce s ((X - planeRotation q hq (-gridAngle β) X) +
            (y γ - planeRotation q hq (-gridAngle β) (y (γ - β)))) -
          rieszForce s (X - planeRotation q hq (-gridAngle β) X)) := by
      funext γ
      simp only [hT, planeRotation_gridNeg, add_gridNeg hS, rot_add_vec]
      congr 3 <;> abel
    rw [hfun]
    refine hb.trans ?_
    have hrs : r ^ (-(s + 1)) * r = r ^ (-s) := by
      rw [← Real.rpow_add_one hr0.ne']; ring_nf
    have hrs0 : 0 ≤ r ^ (-(s + 1)) := (Real.rpow_pos_of_pos hr0 _).le
    have hin : Cw * (r * R0 * (C18 * a1) + r⁻¹ * anorm ρ 0 (fun γ =>
        (y γ - planeRotation q hq (gridAngle β) (y (γ + β))) +
          (y γ - planeRotation q hq (-gridAngle β) (y (γ - β))))) ≤ r * A * a2 := by
      have e1 : r⁻¹ * anorm ρ 0 (fun γ => (y γ - planeRotation q hq (gridAngle β) (y (γ + β))) +
          (y γ - planeRotation q hq (-gridAngle β) (y (γ - β)))) ≤ r * (C18 * a2) := by
        calc _ ≤ r⁻¹ * (C18 * r ^ 2 * a2) := mul_le_mul_of_nonneg_left hDD' (inv_pos.2 hr0).le
          _ = r * (C18 * a2) := by field_simp
      have e2 : r * R0 * (C18 * a1) ≤ r * R0 * (C18 * a2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha12 hC18.le) (by positivity)
      calc _ ≤ Cw * (r * R0 * (C18 * a2) + r * (C18 * a2)) := by
            exact mul_le_mul_of_nonneg_left (add_le_add e2 e1) hCw
        _ = r * A * a2 := by rw [hA]; ring
    calc r ^ (-(s + 1)) * _ ≤ r ^ (-(s + 1)) * (r * A * a2) := mul_le_mul_of_nonneg_left hin hrs0
      _ = A * r ^ (-s) * a2 := by rw [← hrs]; ring
  -- assemble
  have hsplit : (fun γ => ∑ β ∈ nzIdx S, T β γ) =
      fun γ => (1 / 2 : ℝ) • ∑ β ∈ nzIdx S, (T β γ + T (gridNeg β) γ) := by
    funext γ; exact sum_nzIdx_pair (fun β => T β γ)
  have hgoal : (fun γ => ∑ β ∈ nzIdx S,
      (rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
        rieszForce s (X - planeRotation q hq (gridAngle β) X))) = fun γ => ∑ β ∈ nzIdx S, T β γ := rfl
  rw [hgoal, hsplit, anorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : anorm ρ 0 (fun γ => ∑ β ∈ nzIdx S, (T β γ + T (gridNeg β) γ)) ≤
      ∑ β ∈ nzIdx S, A * ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ^ (-s) * a2 :=
    (anorm_sum_le ρ 0 (nzIdx S) (fun β γ => T β γ + T (gridNeg β) γ)).trans (sum_le_sum hper)
  have hlat : ∑ β ∈ nzIdx S, ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ^ (-s) ≤
      (2 * Real.pi) ^ (-s) * (M : ℝ) ^ s * (L * (1 + Real.log M) * (M : ℝ) ^ max ((q : ℝ) - s) 0) := by
    calc _ ≤ ∑ β ∈ nzIdx S, (2 * Real.pi) ^ (-s) * (M : ℝ) ^ s * ((supAbs (repVec β) : ℕ) : ℝ) ^ (-s) :=
          sum_le_sum fun β hβ => (r_rpow_le hq1 hs hM hS hβ).2
      _ = (2 * Real.pi) ^ (-s) * (M : ℝ) ^ s * ∑ β ∈ nzIdx S, ((supAbs (repVec β) : ℕ) : ℝ) ^ (-s) := by
          rw [mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact grid_sum_le hq1 hM s
  have hpow : (M : ℝ) ^ s * (M : ℝ) ^ max ((q : ℝ) - s) 0 = (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) :=
    (Real.rpow_add hM0 _ _).symm
  have hlog : 0 ≤ 1 + Real.log M := by
    have : (1 : ℝ) ≤ M := by
      have := hM ⟨0, hq1⟩; have := hS ⟨0, hq1⟩
      exact_mod_cast (show 1 ≤ M by omega)
    linarith [Real.log_nonneg this]
  have ha20 : 0 ≤ a2 := anorm_nonneg _ _ _
  calc 1 / 2 * anorm ρ 0 (fun γ => ∑ β ∈ nzIdx S, (T β γ + T (gridNeg β) γ))
      ≤ 1 / 2 * (A * a2 * ∑ β ∈ nzIdx S,
          ‖fun l => 2 * Real.pi * (shortRep (β l) : ℝ) / (S l : ℝ)‖ ^ (-s)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans (le_of_eq ?_)) (by norm_num)
        rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
    _ ≤ 1 / 2 * (A * a2 * ((2 * Real.pi) ^ (-s) * (M : ℝ) ^ s *
          (L * (1 + Real.log M) * (M : ℝ) ^ max ((q : ℝ) - s) 0))) := by
        gcongr
    _ = 1 / 2 * A * ((2 * Real.pi) ^ (-s) * L) * (1 + Real.log M) *
          ((M : ℝ) ^ s * (M : ℝ) ^ max ((q : ℝ) - s) 0) * a2 := by ring
    _ = _ := by rw [hpow]

end KineticRiesz.Impl.LaneA.ThClassWithinGrid
