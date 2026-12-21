module

public import KineticRiesz.Pro.TopAmplitude
public import KineticRiesz.Pro.TailBoundary
public import KineticRiesz.Pro.BootIntegral

/-! # Contracted spatial estimate for the genuine top-order field terms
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

open KineticRiesz.Pro.Packet

variable {k j : ℕ} {s σ : ℝ}

/-- Both orders are covered by j+1=m+k with k=1,2. The vector V is the top pair. -/
theorem contracted_average (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : 0 < s) (hsd : s < d) (hσ : 0 < σ) (hσs : s + 2 - d ≤ σ)
    (hk : k = 1 ∨ k = 2) (hj : j + 1 = m + k)
    (R R₀ : ℝ) (hR₀ : 0 ≤ R₀) (K A B L : ℝ) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ δ κ M : ℝ), 1/2 ≤ τ → τ < 1 → δ < s →
      12 * |κ| * M / (s - δ) ≤ 1 → ∀ (y : Pos d) (Z E : ℝ → Pos d → Pos d),
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ) →
      (∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
        derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
          (κ * (1 - u) ^ (s - 2)) • E u (Z u ξ)) →
      (∀ ξ, Z 0 ξ = ξ) → (∀ ξ, Z τ ξ = y) →
      (∀ v ∈ Icc (0 : ℝ) τ, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : Pos d,
        ‖iteratedFDeriv ℝ i (E v) x‖ ≤ M * (1 - v) ^ (-δ)) →
      ∀ u ∈ Ico (0 : ℝ) τ, ∀ (N : ℝ) (q : Phase d → ℝ), ContDiff ℝ ∞ q →
      (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) →
      CkB m N (spatialDensity q) → tsupport (spatialDensity q) ⊆ closedBall 0 R →
      E u = rieszFieldSmooth s q →
      ∀ (b : Pos d → V →L[ℝ] ℝ) (Γ : Phase d → V →L[ℝ] V)
        (a : Phase d → FTen d j →L[ℝ] V) (U : Pos d → Phase d),
      CkBOn 2 L b → (∀ ξ : Pos d, R₀ < ‖ξ‖ → b ξ = 0) →
      CkBOn 2 (B * (τ-u)) Γ → CkBOn 2 A a → ContDiff ℝ 2 U →
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ K) →
      Integrable (fun ξ => b ξ (Γ (U ξ)
        (a (U ξ) (iteratedFDeriv ℝ j (E u) (Z u ξ))))) ∧
      |∫ ξ, b ξ (Γ (U ξ) (a (U ξ) (iteratedFDeriv ℝ j (E u) (Z u ξ))))| ≤
        (τ-u) * (C * N * (τ-u)^(-σ)) := by
  obtain ⟨D, _, hD⟩ := amplitudes d j V K A B L hK hA hB hL
  obtain ⟨C, hC, hc⟩ := packet_boundary_average hs hsd hσ hσs R hk R₀ hR₀ D
  refine ⟨Fintype.card (Index d j) * C, by positivity, ?_⟩
  intro τ δ κ M hτ hτ1 hδ hsm y Z E hZ hE hode h0 hy hEb u hu N q hq hdec hρ hR he
  intro b Γ a U hb hbs hΓ ha hU hUb
  have hr := sub_pos.mpr hu.2
  obtain ⟨f, hf, hf0, hfe⟩ := hD (τ-u) hr b Γ a U hb hΓ ha hU hUb
  have hc' := hc τ δ κ M hτ hτ1 hδ hsm y Z E hZ hE hode h0 hy hEb
    u hu N m j hj q hq hdec hρ hR he
  let T := fun ξ => iteratedFDeriv ℝ j (E u) (Z u ξ)
  have hi := scalar_average (F := fun ξ => b ξ (Γ (U ξ) (a (U ξ) (T ξ))))
    (M := T) (f := f) hr (fun ξ => hfe ξ (T ξ))
    (B := C * N * (τ-u)^(-σ))
    (fun i => hc' (f i) (hf i) (fun ξ hξ => hf0 i ξ (hbs ξ hξ)) i.1 i.2)
  exact ⟨hi.1, hi.2.trans (le_of_eq (by ring))⟩

/-- Direct time integration of an already integrable weighted term. The bound
on the open interval suffices, with no division by the time difference at τ. -/
theorem integrated_bound {δ τ C : ℝ} (hδ : 0 < δ)
    (hσ2 : σ < 2) (hσs : σ ≤ s) (hτ : 1/2 ≤ τ) (hτ1 : τ < 1) (hC : 0 ≤ C)
    (H : ℝ → ℝ) (hi : IntervalIntegrable (fun u => (1-u)^(s-2) * H u) volume 0 τ)
    (hh : ∀ u ∈ Ioo 0 τ, |H u| ≤ (τ-u) * (C * (1-u)^(-δ) * (τ-u)^(-σ))) :
    |∫ u in (0:ℝ)..τ, (1-u)^(s-2) * H u| ≤ C * timeConstant s δ σ * (1-τ)^(-δ) := by
  have hτ0 : 0 ≤ τ := by linarith
  let g := fun u => C * ((τ-u)^(1-σ) * (1-u)^(s-2-δ))
  have hg : IntervalIntegrable g volume 0 τ :=
    (time_envelope hτ0 hτ1 hσ2 _).const_mul C
  have hh' : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc 0 τ → ‖(1-u)^(s-2) * H u‖ ≤ g u := by
    have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({τ} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton
    filter_upwards [h1] with u hu hmem
    have hur := hmem.2.lt_of_ne (fun h => hu (mem_singleton_iff.2 h))
    have hr : 0 < τ-u := sub_pos.2 hur
    have hq : 0 < 1-u := sub_pos.2 (hur.trans hτ1)
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1-u)^(s-2))]
    refine (mul_le_mul_of_nonneg_left (hh u ⟨hmem.1,hur⟩) (by positivity)).trans (le_of_eq ?_)
    rw [sub_eq_add_neg (1:ℝ) σ, Real.rpow_add hr, Real.rpow_one,
      sub_eq_add_neg (s-2) δ,Real.rpow_add hq]
    ring
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ0 hh' hg).trans ?_
  have h := KineticRiesz.Impl.LaneH.Packet.time_integral_le (q := 1-τ)
    (s := s) hδ hσ2 hσs (sub_pos.2 hτ1) (by linarith)
  rw [sub_sub_cancel] at h
  unfold g
  rw [intervalIntegral.integral_const_mul, mul_assoc C]
  exact mul_le_mul_of_nonneg_left h hC

#print axioms contracted_average
#print axioms integrated_bound
end KineticRiesz.Pro.Top
end
