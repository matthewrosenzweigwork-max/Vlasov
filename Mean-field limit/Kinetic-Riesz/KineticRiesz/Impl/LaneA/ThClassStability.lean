module

public import KineticRiesz.Impl.LaneA.ThClassStabRun
public import KineticRiesz.Impl.LaneA.ThClassStabNum
public import KineticRiesz.Impl.LaneA.ThClassForcebound

/-!
# th:class TC-19 (author A): stability of the array dynamics, source l.4823-4865

`tc19_stability` is the 6th example of `Workers/A/shared/TC17_19_interface.lean.txt` (fce11d8c) verbatim (P58-1 byte check:
probes/tc19/tc19_stmt_bytecheck.log). Route PRD-58 (accepted by H, REVIEW_PRD58.md 5e5a89e7): `ε = n^{-γ}`,
`γ = (1 - β(s-q)₊)/4`, the touching-barrier Gronwall `gronwall_touch` with barrier `M = ε n^{-A-2}`, the rate clamped by
`projIcc` (continuous on `ℝ`), `m ∈ [n^β/2, 2n^β]` from `IsGridFamily` (`side_bounds_ev`), and `C₀ = C + 2` with `C` the
constant of eq:forcebound (`tc18bc_forcebound`, TC-18b/c). The within-grid constant is `c = δ/π`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassFbGrowth
  KineticRiesz.Impl.LaneA.ThClassForcebound

/-- **TC-19** (l.4823-4865). Statement: the interface text verbatim. -/
theorem tc19_stability :
  ∀ (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d), 2 ≤ d → 0 ≤ s → s < (d : ℝ) - 1 → 2 ≤ d - q →
    orbitExcess d q s < 1 / 4 → 0 < q →
  ∀ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ) (m : ℕ → ℕ),
    PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ → IsGridFamily q β η lam nG m side →
  ∀ K : Set (Pos d), IsCompact K → ∀ δ T : ℝ, 0 < δ → 0 < T → ∀ Csp : ℝ,
  ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ ∀ N, N₀ ≤ N →
    ∀ (spec exc : Finset (Fin (nG N))), spec ⊆ exc →
    (∀ i, i ∉ exc → ∀ l, side N i l = m N) →
    (∀ i ∈ spec, ∀ l, |(side N i l : ℝ) - m N| ≤ Csp * Real.sqrt (m N)) →
    (∀ i ∈ exc \ spec, ∀ l, |(side N i l : ℝ) - m N| ≤ Csp * (nG N : ℝ) ^ lam) →
    ∀ (Ξ : ℝ → Fin (nG N) → Phase d),
    let n : ℝ := nG N
    let a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
    let Jr : Fin (nG N) → Fin (nG N) → Pos d → Pos d → Pos d := fun i j u u' =>
      if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (side N j)) : ℝ)⁻¹ •
          ∑ α' : GridIdx (side N j), rieszForce s (u - planeRotation q hq (gridAngle α') u')
      else angAvgForce s q hq u u'
    let Λ : ℝ → ℝ := fun t =>
      1 + ⨆ i, n⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Ξ t i).1 (Ξ t j).1 ^ (-a - 1)
    -- eq:reps on [0,T]
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, selfForce s q hq N (side N i) (Ξ t i).1 +
        ∑ j ∈ Finset.univ.erase i, gridWeight N (side N) j • Jr i j (Ξ t i).1 (Ξ t j).1) (Icc 0 T) t) →
    -- σ > T: the comparison region up to T
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i, (Ξ t i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (Ξ t i).1) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → n ^ (-A) < gridDist q hq (Ξ t i).1 (Ξ t j).1) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
      n ^ (-A') < gridDist q hq (Ξ t i).1 (Ξ t j).1) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
      n ^ (-A'') < gridDist q hq (Ξ t i).1 (Ξ t j).1) →
    IntervalIntegrable Λ volume 0 T → ∫ t in (0 : ℝ)..T, Λ t ≤ n ^ (2 * R) →
    ∀ (yw : ((i : Fin (nG N)) → GridIdx (side N i) → Pos d) × ((i : Fin (nG N)) → GridIdx (side N i) → Pos d)),
    NoiseOK θ yw.1 yw.2 →
    let field : ((Σ i, GridIdx (side N i)) → Phase d) → (Σ i, GridIdx (side N i)) → Phase d := fun Z b =>
      ((Z b).2, (N : ℝ)⁻¹ • ∑ b' ∈ Finset.univ.erase b, rieszForce s ((Z b).1 - (Z b').1))
    let IsSol : (ℝ → (Σ i, GridIdx (side N i)) → Phase d) → Prop := fun Zc =>
      Zc 0 = arrayMap hq (Ξ 0, yw) ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Zc (field (Zc t)) (Icc 0 T) t
    (∃ Zc, IsSol Zc) ∧
    ∀ Zc, IsSol Zc → ∀ t ∈ Icc (0 : ℝ) T,
      (∀ b : Σ i, GridIdx (side N i),
        ‖Zc t b - phaseRotation q hq (gridAngle b.2) (Ξ t b.1)‖ ≤ Real.exp (-(n ^ θ) / 2)) ∧
      (∀ b b' : Σ i, GridIdx (side N i), b.1 ≠ b'.1 →
        gridDist q hq (Ξ t b.1).1 (Ξ t b'.1).1 / 2 ≤ ‖(Zc t b).1 - (Zc t b').1‖) ∧
      (∀ (i : Fin (nG N)) (γ α : GridIdx (side N i)), (∃ l, (α l).val ≠ 0) →
        c * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side N i l : ℝ)‖ ≤
          ‖(Zc t ⟨i, γ⟩).1 - (Zc t ⟨i, γ + α⟩).1‖) := by
  intro d q s hq hd hs0 hsd hdq he hq0 β η lam A A' A'' R θ nG side m hP hG K hK δ T hδ hT Csp
  obtain ⟨Cf, cf, N₁, hCf, hcf, hFB⟩ :=
    tc18bc_forcebound d q s hq hd hs0 hsd hdq he hq0 β η lam A A' A'' R θ nG side m hP hG K hK δ hδ Csp
  obtain ⟨Cd, hCd0, hCd⟩ := exists_within_lower hq hq0
  obtain ⟨hβ, -, -, hlam, -, hAA', hA'A'', hA''0, hR0, hRθ, -, hβe, -, -, -, -, -, -, hθβ, -, -⟩ := hP
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = (1 - β * max (s - (q : ℝ)) 0) / 4 := ⟨_, rfl⟩
  have he0 : 0 ≤ max (s - (q : ℝ)) 0 := le_max_right _ _
  have hγ0 : 0 < γ := by rw [hγdef]; linarith
  have hγ1 : γ ≤ 1 := by rw [hγdef]; nlinarith [mul_nonneg hβ.le he0]
  have hA2 : 0 < A + 2 := by linarith
  have hnum := (tendsto_nG hG hβ hlam).eventually
    (tc19_numerics_ev (Cd := Cd) (δ := δ) hR0 hRθ hθβ hcf hT hCf.le hγ0 hγ1 hA2 hδ hCd0.le)
  have heps := (tendsto_nG hG hβ hlam).eventually (eps2_le_ev hβ he0 hβe)
  obtain ⟨Cg, hGev⟩ := hG.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((hnum.and heps).and (side_bounds_ev hG)).and (hGev.and (eventually_ge_atTop N₁)))
  refine ⟨δ / Real.pi, N₀, div_pos hδ Real.pi_pos, fun N hN spec exc hse hcube hspec hexs Ξ => ?_⟩
  obtain ⟨⟨⟨hn, hep⟩, hside⟩, ⟨hpos, -⟩, hN1⟩ := hN₀ N hN
  obtain ⟨hn1, hγle, hρT, hB, hBE, h4, hCdthr⟩ := hn
  have heps2 := (hep (m N) hside.1 hside.2).2
  rw [← hγdef] at heps2
  intro n a Jr Λ hΞ hKr hsA hsA' hsA'' _hΛi hΛint yw hNoise field IsSol
  have hn0 : (0 : ℝ) < (nG N : ℝ) := by linarith
  have hnR1 : 1 ≤ (nG N : ℝ) ^ R := Real.one_le_rpow hn1 hR0.le
  have hεpos : 0 < (nG N : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hn0 _
  have hnA : 0 < (nG N : ℝ) ^ (-A) := Real.rpow_pos_of_pos hn0 _
  have hΞc : ∀ i, ContinuousOn (fun t => Ξ t i) (Icc 0 T) := fun i t ht =>
    (hΞ i t ht).continuousWithinAt
  have hA0b : 3 * (nG N : ℝ) ^ R * (nG N : ℕ) * Real.exp (-((nG N : ℕ) : ℝ) ^ θ) ≤
      3 * (nG N : ℝ) ^ (1 + R) * Real.exp (-((nG N : ℝ) ^ θ)) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    exact le_of_eq (by ring)
  have hFB' : ∀ t ∈ Icc (0 : ℝ) T, ∀ (y : (i : Fin (nG N)) → GridIdx (side N i) → Pos d) (ρ : ℝ),
      0 ≤ ρ → ρ ≤ 1 → ∑ i, anorm ρ 1 (y i) ≤ (nG N : ℝ) ^ (-A - 2) →
      ∑ i, anorm ρ 0 (wdotA s hq N (side N) exc (fun j => (Ξ t j).1) y i) ≤
        Cf * Λ t * ∑ i, anorm ρ 0 (y i) + Cf * ((nG N : ℝ) ^ (-γ)) ^ 2 * ∑ i, anorm ρ 2 (y i) +
          Real.exp (-(cf * (nG N : ℝ) ^ (β - A'))) := by
    intro t ht y ρ hρ0 hρ1 hg
    have h := hFB N hN1 spec exc hse hcube hspec hexs (fun j => (Ξ t j).1) y ρ hρ0 hρ1 (hKr t ht)
      (fun i j hij => (hsA t ht i j hij).le) (fun i j hij h => (hsA' t ht i j hij h).le)
      (fun i j hij h => (hsA'' t ht i j hij h).le)
    have h2 : ∑ i, anorm ρ 0 (wdotA s hq N (side N) exc (fun j => (Ξ t j).1) y i) ≤
        Cf * Λ t * ∑ i, anorm ρ 0 (y i) +
          Cf * ((1 + Real.log (m N)) * (m N : ℝ) ^ max (s - q) 0 / (nG N : ℝ)) * ∑ i, anorm ρ 2 (y i) +
          Real.exp (-(cf * (nG N : ℝ) ^ (β - A'))) := h hg
    have hY : 0 ≤ ∑ i, anorm ρ 2 (y i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps2 hCf.le) hY
    linarith
  exact tc19_fixed hq hpos s N exc Ξ Λ yw (T := T) (nR := (nG N : ℝ) ^ R) (ε := (nG N : ℝ) ^ (-γ))
    (C := Cf) (C₀ := Cf + 2) (η := Real.exp (-(cf * (nG N : ℝ) ^ (β - A'))))
    (thr := (nG N : ℝ) ^ (-A - 2)) (A0b := 3 * (nG N : ℝ) ^ (1 + R) * Real.exp (-((nG N : ℝ) ^ θ)))
    (L := (nG N : ℝ) ^ (2 * R)) (E2 := Real.exp (-((nG N : ℝ) ^ θ) / 2)) (nA := (nG N : ℝ) ^ (-A))
    (δ := δ) (Cd := Cd) (θ := θ) hT.le hΞ (fun t ht i l => (hKr t ht i).2 l) hsA
    (continuousOn_Lam hq Ξ hΞc hnA hsA) (fun t ht => Lam_nonneg hq (Ξ t) hn0.le hnA (hsA t ht)) hΛint hFB'
    hNoise hnR1 hεpos hγle hCf.le (by linarith) (by linarith) (Real.exp_pos _).le hρT hA0b hB hBE h4 hnA hδ
    hCd0.le hCd hCdthr
