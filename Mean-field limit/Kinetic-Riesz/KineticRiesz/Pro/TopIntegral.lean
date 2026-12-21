module

public import KineticRiesz.Pro.TopSpatial
public import KineticRiesz.Pro.PropRest


/-! # Integrated estimate for the genuine top-order field terms
Combines the C² bound for each amplitude with the boundary-map averaging
estimate. The time difference r remains explicit through integration. -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneM.Packet.TopEvalBound KineticRiesz.Impl.LaneM.Packet.TopAffine
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

open KineticRiesz.Pro.Packet KineticRiesz.Pro.Propagator

variable {k j : ℕ} {s σ δ : ℝ}

/-- Both orders are covered by j+1=m+k with k=1,2. The vector V is the top pair. -/
theorem integrated_contraction (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : 0 < s) (hsd : s < d) (hσ : 0 < σ) (hσs : s + 2 - d ≤ σ)
    (hδ : 0 < δ) (hδs : δ < s) (hσ2 : σ < 2) (hσle : σ ≤ s)
    (hk : k = 1 ∨ k = 2) (hj : j + 1 = m + k)
    (R R₀ : ℝ) (hR₀ : 0 ≤ R₀) (K A B L N : ℝ) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hN : 0 ≤ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ κ M : ℝ), 1/2 ≤ τ → τ < 1 →
      12 * |κ| * M / (s - δ) ≤ 1 → ∀ (y : Pos d) (Z E : ℝ → Pos d → Pos d),
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ) →
      (∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
        derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
          (κ * (1 - u) ^ (s - 2)) • E u (Z u ξ)) →
      (∀ ξ, Z 0 ξ = ξ) → (∀ ξ, Z τ ξ = y) →
      (∀ v ∈ Icc (0 : ℝ) τ, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : Pos d,
        ‖iteratedFDeriv ℝ i (E v) x‖ ≤ M * (1 - v) ^ (-δ)) →
      (∀ u ∈ Ico (0 : ℝ) τ, ∃ q : Phase d → ℝ, ContDiff ℝ ∞ q ∧
        (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) ∧
        CkB m (N * (1-u)^(-δ)) (spatialDensity q) ∧ tsupport (spatialDensity q) ⊆ closedBall 0 R ∧
        E u = rieszFieldSmooth s q) →
      ∀ (b : Pos d → V →L[ℝ] ℝ) (Γ : ℝ → Phase d → V →L[ℝ] V)
        (a : ℝ → Phase d → FTen d j →L[ℝ] V) (U : Pos d → Phase d),
      CkBOn 2 L b → (∀ ξ : Pos d, R₀ < ‖ξ‖ → b ξ = 0) →
      (∀ u ∈ Icc 0 τ, CkBOn 2 (B * (τ-u)) (Γ u)) →
      (∀ u ∈ Icc 0 τ, CkBOn 2 A (a u)) → ContDiff ℝ 2 U →
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ K) →
      ContinuousOn (fun p : ℝ × Phase d => Γ p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Phase d => a p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (E p.1) p.2) (Icc 0 τ ×ˢ univ) →
      |∫ u in (0 : ℝ)..τ, (1-u)^(s-2) *
        ∫ ξ, b ξ (Γ u (U ξ) (a u (U ξ) (iteratedFDeriv ℝ j (E u) (Z u ξ))))| ≤ D * (1-τ)^(-δ) := by
  obtain ⟨C,hC,hc⟩ := contracted_average V hs hsd hσ hσs hk hj R R₀ hR₀ K A B L hK hA hB hL
  refine ⟨C * N * timeConstant s δ σ, mul_nonneg (mul_nonneg hC hN) (timeConstant_nonneg hδ hσ2), ?_⟩
  intro τ κ M hτ hτ1 hsm y Z E hZ hE hode h0 hy hEb hq b Γ a U hb hbs hΓ ha hU hUb hΓc hac hEc
  let H := fun u => ∫ ξ, b ξ (Γ u (U ξ) (a u (U ξ) (iteratedFDeriv ℝ j (E u) (Z u ξ))))
  refine integrated_bound hδ hσ2 hσle hτ hτ1 (mul_nonneg hC hN) H ?_ ?_
  · have hbc : HasCompactSupport b :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos d) R₀)
        fun ξ hξ => Classical.byContradiction fun hn => hξ (hbs ξ (not_le.1 (mem_closedBall_zero_iff.not.1 hn)))
    have hu : ContinuousOn (fun u => (1-u)^(s-2)) (Icc 0 τ) := by
      refine (continuousOn_const.sub continuousOn_id).rpow_const ?_
      exact fun u hu => Or.inl (sub_ne_zero.mpr (hu.2.trans_lt hτ1).ne')
    have hUc : ContinuousOn (fun p : ℝ × Pos d => (p.1,U p.2)) (Icc 0 τ ×ˢ univ) :=
      (continuous_fst.prodMk (hU.continuous.comp continuous_snd)).continuousOn
    have hmap : MapsTo (fun p : ℝ × Pos d => (p.1,U p.2)) (Icc 0 τ ×ˢ univ) (Icc 0 τ ×ˢ univ) :=
      fun _ hp => ⟨hp.1,mem_univ _⟩
    exact avg_int (F := fun u ξ => Γ u (U ξ) (a u (U ξ) (iteratedFDeriv ℝ j (E u) (Z u ξ))))
      (by linarith) hu hb.1.continuous hbc
      ((hΓc.comp hUc hmap).clm_apply ((hac.comp hUc hmap).clm_apply
        (hEc.comp (continuousOn_fst.prodMk hZ.continuousOn) (fun _ hp => ⟨hp.1,mem_univ _⟩))))
  · intro u hu
    have huv : u ∈ Ico 0 τ := ⟨hu.1.le,hu.2⟩
    have huc : u ∈ Icc 0 τ := ⟨hu.1.le,hu.2.le⟩
    obtain ⟨q, hqc, hdec, hρ, hR, he⟩ := hq u huv
    exact (hc τ δ κ M hτ hτ1 hδs hsm y Z E hZ hE hode h0 hy hEb u huv _ q hqc hdec hρ hR he
      b (Γ u) (a u) U hb hbs (hΓ u huc) (ha u huc) hU hUb).2.trans (le_of_eq (by ring))

#print axioms integrated_contraction
end KineticRiesz.Pro.Top
end
