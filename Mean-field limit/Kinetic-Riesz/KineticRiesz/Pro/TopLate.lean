module

public import KineticRiesz.Pro.TopIntegral
public import KineticRiesz.Pro.TailMap

/-! # Estimate of the top pair on the terminal inverse graph (lines 7455–7546)
The constants in the two contractions are independent of the terminal point,
terminal time, family of fields, and coupling. This is the integral in
`density_split` before adding the low-order remainder. -/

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

open KineticRiesz.Pro.Propagator
variable {s δ : ℝ}

theorem combine_late {τ κ C₀ C₁ C₂ x a u v : ℝ} (hτ : 1/2 ≤ τ) (hτ1 : τ < 1)
    (hδ : 0 < δ) (he : x = κ * (a + (u + v))) (hr : |a| ≤ C₀)
    (h₁ : |u| ≤ C₁ * (1-τ)^(-δ)) (h₂ : |v| ≤ C₂ * (1-τ)^(-δ)) :
    |x| ≤ (C₀ + (C₁ + C₂)) * |κ| * (1-τ)^(-δ) := by
  have hp : 1 ≤ (1-τ)^(-δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (sub_pos.2 hτ1) (by linarith) (neg_nonpos.2 hδ.le)
  have h₀ := hr.trans (le_mul_of_one_le_right ((abs_nonneg a).trans hr) hp)
  rw [he,abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add h₀ ((abs_add_le _ _).trans (add_le_add h₁ h₂)))) (abs_nonneg κ)).trans
      (le_of_eq (by ring))

theorem late_average (hd : 2 ≤ d) (hm : 8 ≤ m) (hs : 0 < s ∧ s < d)
    (hδ : 0 < δ) (hδs : δ < s) (hc : HasCompactSupport G)
    (K L M N R : ℝ) (hK : 1 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ τ κ : ℝ, 1/2 ≤ τ → τ < 1 → |κ| * M / (s-δ) ≤ c →
      ∀ (Y : ℝ → Phase d → Pos d) (E : ℝ → Pos d → Pos d),
      (∀ u ∈ Icc (0 : ℝ) τ, ContDiff ℝ ∞ (E u)) →
      (∀ u ∈ Icc (0 : ℝ) τ, CkBOn (m - 1) (M * (1 - u) ^ (-δ)) (E u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 τ ×ˢ univ)) →
      (∀ u ∈ Icc (0 : ℝ) τ, ContDiff ℝ ∞ (Y u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 τ ×ˢ univ)) →
      (∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc 0 τ) ∧ Y 0 p = p.1 ∧
        derivWithin (fun u => Y u p) (Icc 0 τ) 0 = p.2 ∧
        ∀ u ∈ Icc (0 : ℝ) τ, derivWithin (derivWithin (fun u => Y u p) (Icc 0 τ)) (Icc 0 τ) u =
          κ • ((1 - u) ^ (s - 2) • E u (Y u p))) →
      (∀ u ∈ Icc (0 : ℝ) τ, ∀ (p : Phase d) (i : ℕ), 1 ≤ i → i ≤ m - 1 → ‖iteratedFDeriv ℝ i (Y u) p‖ ≤ 3) →
      ContDiffOn ℝ 3 (fun p : ℝ × Phase d => Y p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ) →
      (∀ u ∈ Ico (0 : ℝ) τ, ∃ q : Phase d → ℝ, ContDiff ℝ ∞ q ∧
        (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) ∧
        CkB m (N * (1-u)^(-δ)) (spatialDensity q) ∧ tsupport (spatialDensity q) ⊆ closedBall 0 R ∧
        E u = rieszFieldSmooth s q) →
      ∀ W : Phase d → Pos d, Low m K (Y τ) W G →
      ∀ (y : Pos d) (b : Pos d → TopPair d m →L[ℝ] ℝ),
      CkBOn 2 L b → (∀ ξ ∉ Prod.fst '' tsupport G, b ξ = 0) →
      |∫ ξ, b ξ (jets m (Y τ) (ξ,W (ξ,y)))| ≤ D * |κ| * (1-τ)^(-δ) := by
  obtain ⟨σ,hσ,hσ2,hσle,hσs⟩ := KineticRiesz.Impl.LaneH.Packet.exists_sigma hd hs.1 hs.2
  have Ht := top_variation d m hm 3
  let A := Ht.choose
  let B := Ht.choose_spec.choose
  let c₀ := Ht.choose_spec.choose_spec.choose
  have Htc := Ht.choose_spec.choose_spec.choose_spec
  have hA := Htc.1
  have hB := Htc.2.1
  have hc₀ := Htc.2.2.1
  have hprop := Htc.2.2.2
  let S := Prod.fst '' tsupport G
  have hS : IsCompact S := hc.isCompact.image continuous_fst
  obtain ⟨r,hr⟩ := hS.isBounded.subset_closedBall (0 : Pos d)
  obtain ⟨D₁,hD₁,h₁⟩ := integrated_contraction (m := m) (k := 1) (j := m)
    (TopPair d m) hs.1 hs.2 hσ hσs hδ hδs hσ2 hσle (Or.inl rfl) rfl
    R |r| (abs_nonneg _) K A B L N hK hA hB hL hN
  obtain ⟨D₂,hD₂,h₂⟩ := integrated_contraction (m := m) (k := 2) (j := m+1)
    (TopPair d m) hs.1 hs.2 hσ hσs hδ hδs hσ2 hσle (Or.inr rfl) rfl
    R |r| (abs_nonneg _) K A B L N hK hA hB hL hN
  have hp := sub_pos.mpr hδs
  have hvol : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  refine ⟨min c₀ (1/12),volume.real S * L * B * A * M / (s-δ) + (D₁ + D₂),
    lt_min hc₀ (by norm_num), by positivity, ?_⟩
  intro τ κ hτ hτ1 hsm Y E hEs hEb hEc hYs hYc hode hYb hY hE hq W h y b hb hbs
  have ht : τ ∈ Icc (0 : ℝ) τ := ⟨by linarith,le_rfl⟩
  have hsm' : 12 * |κ| * M / (s - δ) ≤ 1 := by
    rw [mul_assoc,mul_div_assoc]
    linarith [hsm.trans (min_le_right _ _)]
  have hbc : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact hS
    (fun ξ hξ => Classical.byContradiction fun hn => hξ (hbs ξ hn))
  have hbs' : ∀ ξ, |r| < ‖ξ‖ → b ξ = 0 :=
    fun ξ hξ => hbs ξ (fun hz => hξ.not_ge ((mem_closedBall_zero_iff.mp (hr hz)).trans (le_abs_self _)))
  let U : Pos d → Phase d := fun ξ => (ξ,W (ξ,y))
  have hU : ContDiff ℝ 2 U := (h.phase_smooth y).of_le (by simp)
  let Z := fun u ξ => Y u (U ξ)
  obtain ⟨hz,h0,hy⟩ := h.boundary_data y hode
  have hZ := h.boundary_regular y hY
  have hEb' : ∀ v ∈ Icc (0 : ℝ) τ, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ i (E v) x‖ ≤ M * (1 - v) ^ (-δ) :=
    fun v hv i _ hi => (hEb v hv).2 i (by omega)
  have H := hprop s δ M κ τ Y E (by linarith) hτ1 hδs (hsm.trans (min_le_left _ _))
      hEs hEb hEc hYs hYc hode hYb
  let Γ := H.choose
  let A₁ := H.choose_spec.choose
  let A₂ := H.choose_spec.choose_spec.choose
  let F := H.choose_spec.choose_spec.choose_spec.choose
  have H₀ := H.choose_spec.choose_spec.choose_spec.choose_spec
  have hie := H₀.1
  have hΓ := H₀.2.1
  have hF := H₀.2.2.1
  have ha := H₀.2.2.2.1
  have hΓc := H₀.2.2.2.2.1
  have ha₁c := H₀.2.2.2.2.2.1
  have ha₂c := H₀.2.2.2.2.2.2.1
  have hFc := H₀.2.2.2.2.2.2.2
  have hΓ' : ∀ u ∈ Icc (0 : ℝ) τ, CkBOn 2 (B * (τ-u)) (Γ τ u) :=
    fun u hu => hΓ u hu τ ⟨hu.2,le_rfl⟩
  have hΓc' : ContinuousOn (fun q : ℝ × Phase d => Γ τ q.1 q.2) (Icc 0 τ ×ˢ univ) :=
    (cont_zero (hΓc 0 (by decide))).comp (continuousOn_const.prodMk continuousOn_id)
      (fun q hq => ⟨hq.1.1,hq.1.2,le_rfl⟩)
  have he := top_exchange (U := U) ht hτ1 hb.1.continuous hbc hU.continuous hYc hEc
    hie hΓc ha₁c ha₂c hFc
  have hR := (remainder_bound (U := U) ht hτ1 hδs hL hB hA hM hS hb hbs
    hU.continuous hΓ hF hΓc hFc).2
  have h₁' := h₁ τ κ M hτ hτ1 hsm' y Z E hZ hE hz h0 hy hEb' hq
    b (Γ τ) A₁ U hb hbs' hΓ' (fun u hu => (ha u hu).1) hU (h.phase_bounds y)
    hΓc' (cont_zero (ha₁c 0 (by decide))) (hEc m)
  have h₂' := h₂ τ κ M hτ hτ1 hsm' y Z E hZ hE hz h0 hy hEb' hq
    b (Γ τ) A₂ U hb hbs' hΓ' (fun u hu => (ha u hu).2) hU (h.phase_bounds y)
    hΓc' (cont_zero (ha₂c 0 (by decide))) (hEc (m+1))
  exact combine_late hτ hτ1 hδ he hR h₁' h₂'

#print axioms late_average
end KineticRiesz.Pro.Top
end
