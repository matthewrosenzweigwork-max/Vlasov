module

public import KineticRiesz.LaneG.Sec5Symmetry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sec. 5 support separation and the symmetric test (PRD-1 condition 1; l.6144-6158)

Internal helpers (not frozen):
* G-a `exists_sec5_bump`: a smooth `[0,1]`-valued test, `= 1` on a neighbourhood of a compact set `A`
  separated from its `S`-image, whose support is disjoint from its `S`-image; `φ + φ ∘ S ≤ 1`.
* G-b `pairPosSet_sep`: the free-flight time-one position support of `law(C, P + U₋)` for pairs is
  separated from its `S`-image under the PRD-1 cap-angle condition ("two narrow caps", l.6150).
* `boostSet_sep`: generic separation from a compact velocity support disjoint from its `S`-image
  (triples, l.6151, with `S = srcS 1 = -1`).
The smallness parameters (`ρ`, `η`) are chosen by the consumer node ("choose the radii ... small").
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open Metric Set

/-! ## G-a: the symmetric bump -/

/-- G-a (l.6156-6158): a smooth test with values in `[0,1]`, equal to one on the closed
`δ'`-thickening of `A`, with support disjoint from its `S`-image. -/
theorem exists_sec5_bump {d : ℕ} (S : Pos d ≃ₗᵢ[ℝ] Pos d) {A : Set (Pos d)} (hA : IsCompact A)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ A, δ ≤ ‖x - S y‖) :
    ∃ δ' > 0, ∃ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ cthickening δ' A, φ x = 1) ∧
      Disjoint (tsupport φ) (S '' tsupport φ) := by
  have h3 : 0 < δ / 3 := by positivity
  have h4 : 0 < δ / 4 := by positivity
  obtain ⟨φ, hφ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ / 3) (E := A)) (isClosed_cthickening (δ := δ / 4))
    (cthickening_subset_thickening' (δ₁ := δ / 4) h3 (by linarith) A)
  have hts : tsupport φ ⊆ cthickening (δ / 3) A := by
    unfold tsupport; rw [hsupp]; exact closure_thickening_subset_cthickening _ _
  refine ⟨δ / 4, h4, φ, hφ, ?_, fun x => hrange ⟨x, rfl⟩, fun x hx => ?_, ?_⟩
  · exact (hA.cthickening (r := δ / 3)).of_isClosed_subset (isClosed_tsupport φ) hts
  · exact (hone x).1 hx
  · rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hball := hA.cthickening_eq_biUnion_closedBall h3.le
    have hx' := hts hx
    have hy' := hts hy
    rw [hball, mem_iUnion₂] at hx' hy'
    obtain ⟨a, ha, hxa⟩ := hx'
    obtain ⟨b, hb, hyb⟩ := hy'
    rw [mem_closedBall, dist_eq_norm] at hxa hyb
    have hSy : ‖S y - S b‖ = ‖y - b‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
    have := hsep a ha b hb
    have htri : ‖a - S b‖ ≤ ‖S y - a‖ + ‖S y - S b‖ := by
      calc ‖a - S b‖ = ‖-(S y - a) + (S y - S b)‖ := by congr 1; abel
        _ ≤ ‖-(S y - a)‖ + ‖S y - S b‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith

/-- Corollary of G-a: `φ + φ ∘ S ≤ 1` (the hypothesis of eq:time, l.5785). -/
theorem sec5_bump_add_le_one {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} (hS : IsSec5Symmetry S)
    {φ : Pos d → ℝ} (hrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hdisj : Disjoint (tsupport φ) (S '' tsupport φ)) (x : Pos d) : φ x + φ (S x) ≤ 1 := by
  by_cases h1 : φ x = 0
  · rw [h1, zero_add]; exact (hrange _).2
  by_cases h2 : φ (S x) = 0
  · rw [h2, add_zero]; exact (hrange _).2
  exfalso
  have hx : x ∈ tsupport φ := subset_tsupport φ h1
  have hSx : S x ∈ tsupport φ := subset_tsupport φ h2
  exact Set.disjoint_left.1 hdisj hx ⟨S x, hSx, hS x⟩

/-! ## G-b: separation of the free-flight time-one position support (pairs) -/

/-- Positions `c + q + σ p n` at time one under free flight from `(C, P + U₋)`, with `‖C‖, ‖P‖ ≤ ρ`,
`U₋ = σ p n`, `σ = ±1`, `n` a unit vector in the cap set `U`, `|p - 1| ≤ η` (l.5841-5843, l.6141-6151). -/
@[expose] def pairPosSet {d : ℕ} (ρ η : ℝ) (U : Set (Pos d)) : Set (Pos d) :=
  {x | ∃ (c q n : Pos d) (p σ : ℝ), ‖c‖ ≤ ρ ∧ ‖q‖ ≤ ρ ∧ n ∈ U ∧ ‖n‖ = 1 ∧ |p - 1| ≤ η ∧
    (σ = 1 ∨ σ = -1) ∧ x = c + q + (σ * p) • n}

theorem norm_sub_smul_sq_ge {d : ℕ} {ε η p p' σ σ' : ℝ} {a b : Pos d} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : |inner ℝ a b| ≤ 2 * ε) (hε : 0 < ε) (h2ε : 2 * ε < 1) (hη1 : η < 1)
    (hp : |p - 1| ≤ η) (hp' : |p' - 1| ≤ η) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) :
    2 * (1 - 2 * ε) * (1 - η) ^ 2 ≤ ‖(σ * p) • a - (σ' * p') • b‖ ^ 2 := by
  have hp1 := (abs_sub_le_iff.1 hp).2
  have hp2 := (abs_sub_le_iff.1 hp').2
  have hp0 : 0 < p := by linarith
  have hp0' : 0 < p' := by linarith
  have habs : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → |τ| = 1 := fun τ h => by
    rcases h with rfl | rfl <;> simp
  set I := inner ℝ a b
  have e : ‖(σ * p) • a - (σ' * p') • b‖ ^ 2 = p ^ 2 + p' ^ 2 - 2 * ((σ * σ') * I) * (p * p') := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, ha, hb, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, habs σ hσ, habs σ' hσ', abs_of_pos hp0,
      abs_of_pos hp0']
    ring
  have hkI : (σ * σ') * I ≤ 2 * ε := by
    have : |(σ * σ') * I| = |I| := by rw [abs_mul, abs_mul, habs σ hσ, habs σ' hσ', one_mul, one_mul]
    linarith [le_abs_self ((σ * σ') * I)]
  have h1 : ((σ * σ') * I) * (p * p') ≤ (2 * ε) * (p * p') :=
    mul_le_mul_of_nonneg_right hkI (mul_pos hp0 hp0').le
  have h2 : 0 ≤ ε * (p - p') ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  have hq1 : (1 - η) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith : 1 - η ≤ p) 2
  have hq2 : (1 - η) ^ 2 ≤ p' ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith : 1 - η ≤ p') 2
  have h3 : (1 - 2 * ε) * (2 * (1 - η) ^ 2) ≤ (1 - 2 * ε) * (p ^ 2 + p' ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [e]
  nlinarith [h1, h2, h3]

/-- G-b (l.6148-6151): under the PRD-1 cap-angle condition, the time-one free-flight position
support of `law(C, P + U₋)` for pairs is uniformly separated from its `S`-image once
`4ρ < √(2(1-2ε)) (1-η)`. -/
theorem pairPosSet_sep {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} {g : Pos d → ℝ} {ε : ℝ} {U : Set (Pos d)}
    {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)} (hcap : IsSec5CapData S g ε U Gr) {ρ η : ℝ}
    (hη1 : η < 1)
    (hsmall : 4 * ρ < Real.sqrt (2 * (1 - 2 * ε)) * (1 - η)) :
    ∃ δ > 0, ∀ x ∈ pairPosSet ρ η U, ∀ y ∈ pairPosSet ρ η U, δ ≤ ‖x - S y‖ := by
  obtain ⟨_, hε, h2ε, -, -, -, -, -, hang⟩ := hcap
  refine ⟨Real.sqrt (2 * (1 - 2 * ε)) * (1 - η) - 4 * ρ, by linarith, ?_⟩
  rintro x ⟨c, q, a, p, σ, hc, hq, haU, ha, hp, hσ, rfl⟩ y ⟨c', q', b, p', σ', hc', hq', hbU, hb, hp', hσ', rfl⟩
  have hSb : ‖S b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hb]
  set u : Pos d := (σ * p) • a - (σ' * p') • S b
  have hsq := norm_sub_smul_sq_ge ha hSb (hang a b ha hb haU hbU) hε h2ε hη1 hp hp' hσ hσ'
  have hs0 : 0 ≤ 1 - 2 * ε := by linarith
  have hsq2 : (Real.sqrt (2 * (1 - 2 * ε)) * (1 - η)) ^ 2 = 2 * (1 - 2 * ε) * (1 - η) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hu : Real.sqrt (2 * (1 - 2 * ε)) * (1 - η) ≤ ‖u‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : 0 ≤ ‖u‖ := norm_nonneg _
    have : ‖u‖ ^ 2 < (Real.sqrt (2 * (1 - 2 * ε)) * (1 - η)) ^ 2 := by
      exact pow_lt_pow_left₀ hlt h0 two_ne_zero
    rw [hsq2] at this
    exact absurd hsq (not_le.2 this)
  set w : Pos d := c + q - (S c' + S q')
  have hw : ‖w‖ ≤ 4 * ρ := by
    have h1 : ‖S c'‖ = ‖c'‖ := LinearIsometryEquiv.norm_map _ _
    have h2 : ‖S q'‖ = ‖q'‖ := LinearIsometryEquiv.norm_map _ _
    calc ‖w‖ ≤ ‖c + q‖ + ‖S c' + S q'‖ := norm_sub_le _ _
      _ ≤ (‖c‖ + ‖q‖) + (‖S c'‖ + ‖S q'‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 4 * ρ := by linarith
  have heq : c + q + (σ * p) • a - S (c' + q' + (σ' * p') • b) = w + u := by
    simp only [w, u, map_add, map_smul]; abel
  rw [heq]
  have : ‖u‖ ≤ ‖w + u‖ + ‖w‖ := by
    calc ‖u‖ = ‖(w + u) - w‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- The pair position set is compact when the cap set `U` is closed. -/
theorem isCompact_pairPosSet {d : ℕ} (ρ η : ℝ) {U : Set (Pos d)} (hU : IsClosed U) :
    IsCompact (pairPosSet ρ η U) := by
  set F : Pos d × Pos d × Pos d × ℝ × ℝ → Pos d :=
    fun z => z.1 + z.2.1 + (z.2.2.2.2 * z.2.2.2.1) • z.2.2.1
  have hF : Continuous F := by fun_prop
  set K : Set (Pos d × Pos d × Pos d × ℝ × ℝ) := closedBall (0 : Pos d) ρ ×ˢ
    (closedBall (0 : Pos d) ρ ×ˢ ((U ∩ sphere 0 1) ×ˢ (Icc (1 - η) (1 + η) ×ˢ ({1, -1} : Set ℝ))))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (((isCompact_sphere _ _).inter_left hU).prod (isCompact_Icc.prod
        ((Set.finite_singleton _).insert _).isCompact)))
  have hEq : pairPosSet ρ η U = F '' K := by
    ext x
    constructor
    · rintro ⟨c, q, n, p, σ, hc, hq, hn, hn1, hp, hσ, rfl⟩
      have := abs_sub_le_iff.1 hp
      exact ⟨(c, q, n, p, σ), ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hq,
        ⟨hn, mem_sphere_zero_iff_norm.2 hn1⟩, ⟨by linarith, by linarith⟩, hσ⟩, rfl⟩
    · rintro ⟨⟨c, q, n, p, σ⟩, ⟨hc, hq, ⟨hn, hn1⟩, ⟨hp1, hp2⟩, hσ⟩, rfl⟩
      exact ⟨c, q, n, p, σ, mem_closedBall_zero_iff.1 hc, mem_closedBall_zero_iff.1 hq, hn,
        mem_sphere_zero_iff_norm.1 hn1, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, hσ, rfl⟩
  rw [hEq]
  exact hK.image hF

/-! ## Generic separation from a compact velocity support (triples, l.6151) -/

/-- Positions `c + q + u` with `‖c‖, ‖q‖ ≤ ρ` and `u ∈ V`. -/
@[expose] def boostSet {d : ℕ} (ρ : ℝ) (V : Set (Pos d)) : Set (Pos d) :=
  {x | ∃ c q u : Pos d, ‖c‖ ≤ ρ ∧ ‖q‖ ≤ ρ ∧ u ∈ V ∧ x = c + q + u}

/-- If the compact velocity support `V` is disjoint from its `S`-image (for triples in `d = 1`,
`S = srcS 1 = -1`: "the support of `U₋` is disjoint from its negative", l.6150-6151), then for small
center and boost radii the time-one free-flight position support is separated from its `S`-image. -/
theorem boostSet_sep {d : ℕ} (S : Pos d ≃ₗᵢ[ℝ] Pos d) {V : Set (Pos d)} (hV : IsCompact V)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ S v) :
    ∃ δ > 0, ∀ ρ : ℝ, 4 * ρ < δ →
      ∀ x ∈ boostSet ρ V, ∀ y ∈ boostSet ρ V, δ - 4 * ρ ≤ ‖x - S y‖ := by
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · refine ⟨1, one_pos, fun ρ _ x hx => ?_⟩
    obtain ⟨_, _, u, _, _, hu, _⟩ := hx
    rw [hVe] at hu; exact absurd hu (Set.notMem_empty u)
  have hc : Continuous fun z : Pos d × Pos d => ‖z.1 - S z.2‖ := by fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := (hV.prod hV).exists_isMinOn (hVne.prod hVne) hc.continuousOn
  have hpos : 0 < ‖z₀.1 - S z₀.2‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (hdisj z₀.1 hz₀.1 z₀.2 hz₀.2))
  refine ⟨‖z₀.1 - S z₀.2‖, hpos, fun ρ _ x hx y hy => ?_⟩
  obtain ⟨c, q, u, hc, hq, hu, rfl⟩ := hx
  obtain ⟨c', q', v, hc', hq', hv, rfl⟩ := hy
  have hm : ‖z₀.1 - S z₀.2‖ ≤ ‖u - S v‖ := isMinOn_iff.1 hmin (u, v) ⟨hu, hv⟩
  set w : Pos d := c + q - (S c' + S q')
  have hw : ‖w‖ ≤ 4 * ρ := by
    have h1 : ‖S c'‖ = ‖c'‖ := LinearIsometryEquiv.norm_map _ _
    have h2 : ‖S q'‖ = ‖q'‖ := LinearIsometryEquiv.norm_map _ _
    calc ‖w‖ ≤ ‖c + q‖ + ‖S c' + S q'‖ := norm_sub_le _ _
      _ ≤ (‖c‖ + ‖q‖) + (‖S c'‖ + ‖S q'‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 4 * ρ := by linarith
  have heq : c + q + u - S (c' + q' + v) = w + (u - S v) := by
    simp only [w, map_add]; abel
  rw [heq]
  have : ‖u - S v‖ ≤ ‖w + (u - S v)‖ + ‖w‖ := by
    calc ‖u - S v‖ = ‖(w + (u - S v)) - w‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

end KineticRiesz.LaneG
