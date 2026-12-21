module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftPos
public import KineticRiesz.Impl.LaneC.ShiftsDefs
public import KineticRiesz.Frozen.LaneC.Sec2.HitDiff

/-!
# Common facts for the conditional shifted hits

Helpers for the conditional wrappers. The shifts `U_j^{ji}` and `E_j^{ji}` are integrated in the
free label `j`, and these lemmas turn the pointwise calm bounds of eq:UD/eq:ED along a whole
`z_j`-fiber into Lipschitz bounds. The shifts of the other label omit `j` (l.2045).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- A calm constant in a nontrivial normed space is nonnegative. -/
theorem calm_nonneg {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup V] {F : E → V} {x₀ : E} {L : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) : 0 ≤ L := by
  by_contra hL
  push_neg at hL
  obtain ⟨x, hx, hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {x₀}ᶜ) (a := x₀))).exists
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : L * ‖x - x₀‖ < 0 := mul_neg_of_neg_of_pos hL hpos
  linarith [norm_nonneg (F x - F x₀)]

/-- `B_i^{ij}` does not depend on `z_j`. -/
theorem Bfield_update_j (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d)
    (t w : ℝ) :
    Bfield K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t w =
      Bfield K χ r₀ M δ H α f Zf src Z i j t w := by
  unfold Bfield
  rw [Function.update_of_ne hij]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter] at hk
  rw [Function.update_of_ne hk.2.2]

theorem Ushift_update_j (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d)
    (t : ℝ) :
    Ushift K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t =
      Ushift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Ushift
  simp_rw [Bfield_update_j K χ r₀ M δ H α f Zf src Z hij z]

theorem Eshift_update_j (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d)
    (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t u =
      Eshift K χ r₀ M δ H α f Zf src Z i j t u := by
  unfold Eshift
  simp_rw [Bfield_update_j K χ r₀ M δ H α f Zf src Z hij z, Function.update_of_ne hij]

/-- `updV`/`updX` of an updated configuration at the same label. -/
theorem updV_update {N : ℕ} (Z : Config d N) (j : Fin N) (z : Phase d) (v : Pos d) :
    updV (Function.update Z j z) j v = Function.update Z j (z.1, v) := by
  unfold updV; rw [Function.update_self, Function.update_idem]

theorem updX_update {N : ℕ} (Z : Config d N) (j : Fin N) (z : Phase d) (x : Pos d) :
    updX (Function.update Z j z) j x = Function.update Z j (x, z.2) := by
  unfold updX; rw [Function.update_self, Function.update_idem]

/-- Calm bounds at every point of the `z_j`-fiber, in both variables, give a jointly Lipschitz
map. In particular the map is measurable. -/
theorem fiber_lipschitz {V : Type*} [NormedAddCommGroup V] {F : Phase d → V} {Lx Lv : ℝ}
    (hx : ∀ z : Phase d, ∀ᶠ x in 𝓝 z.1, ‖F (x, z.2) - F z‖ ≤ Lx * ‖x - z.1‖)
    (hv : ∀ z : Phase d, ∀ᶠ v in 𝓝 z.2, ‖F (z.1, v) - F z‖ ≤ Lv * ‖v - z.2‖) :
    (∀ x a b, ‖F (x, a) - F (x, b)‖ ≤ Lv * ‖a - b‖) ∧
    (∀ v a b, ‖F (a, v) - F (b, v)‖ ≤ Lx * ‖a - b‖) ∧ Continuous F := by
  have hV : ∀ x a b, ‖F (x, a) - F (x, b)‖ ≤ Lv * ‖a - b‖ := by
    intro x a b
    refine lipschitz_of_calm (F := fun v => F (x, v)) (fun c => ?_) b a
    exact hv (x, c)
  have hX : ∀ v a b, ‖F (a, v) - F (b, v)‖ ≤ Lx * ‖a - b‖ := by
    intro v a b
    refine lipschitz_of_calm (F := fun x => F (x, v)) (fun c => ?_) b a
    exact hx (c, v)
  refine ⟨hV, hX, ?_⟩
  have hLip : ∀ p q : Phase d, dist (F p) (F q) ≤ (max Lx 0 + max Lv 0) * dist p q := by
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    have e : F p - F q = (F (p.1, p.2) - F (q.1, p.2)) + (F (q.1, p.2) - F (q.1, q.2)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := hX p.2 p.1 q.1
    have h2 := hV q.1 p.2 q.2
    have n1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
    have n2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    have m1 : Lx * ‖p.1 - q.1‖ ≤ max Lx 0 * ‖p - q‖ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left n1 (le_max_right _ _))
    have m2 : Lv * ‖p.2 - q.2‖ ≤ max Lv 0 * ‖p - q‖ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left n2 (le_max_right _ _))
    linarith
  exact (LipschitzWith.of_dist_le_mul (K := (max Lx 0 + max Lv 0).toNNReal) fun p q => by
    rw [Real.coe_toNNReal _ (by positivity)]; exact hLip p q).continuous

/-- `C N^{-δ/4} ≤ ε` eventually. -/
theorem eventually_small (C ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → C * (N : ℝ) ^ (-(δ / 4)) ≤ ε := by
  have ht : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(δ / 4))) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨N₁, fun N hN => (hN₁ N hN).le⟩

end KineticRiesz.Impl.LaneC.LemFieldderAux
