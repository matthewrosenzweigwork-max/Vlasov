module
public import KineticRiesz.Pro.ClassClose

/-! The three exceptional sets for the representative comparison. All
probabilities may be taken as outer measures. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s T : ℝ}
variable {K : Set (Pos d)} {δ Csp A A' A'' R lam : ℝ}

/-- Representative trajectories on a survivor set, before imposing
the error and integrated Λ tests. -/
def survivors (s : ℝ) (hq : 2 * q ≤ d) (lam A A' A'' : ℝ)
    (K : Set (Pos d)) (δ T Csp : ℝ) (N m : ℕ) (side : Fin n → Fin q → ℕ)
    (Y : ℝ → Config d n → Config d n) (S : Set (Config d n))
    (acc : ℝ → Config d n → Fin n → Pos d) : Prop :=
  ∃ (spec exc : Finset (Fin n)), spec ⊆ exc ∧
    (∀ i, i ∉ exc → ∀ l, side i l = m) ∧
    (∀ i ∈ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * Real.sqrt m) ∧
    (∀ i ∈ exc \ spec, ∀ l, |(side i l : ℝ) - m| ≤ Csp * (n : ℝ) ^ lam) ∧
    ∀ x ∈ S, Y 0 x = x ∧
    let Ξ := fun t => Y t x
    let nr : ℝ := n
    let Jr : Fin n → Fin n → Pos d → Pos d → Pos d := fun i j u u' =>
      if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
          ∑ α' : GridIdx (side j), rieszForce s (u - planeRotation q hq (gridAngle α') u')
      else angAvgForce s q hq u u'
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t' => Ξ t' i)
      ((Ξ t i).2, acc t x i) (Icc 0 T) t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, acc t x i = selfForce s q hq N (side i) (Ξ t i).1 +
      ∑ j ∈ Finset.univ.erase i, gridWeight N side j • Jr i j (Ξ t i).1 (Ξ t j).1) ∧
    -- σ > T: the comparison region up to T
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i, (Ξ t i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (Ξ t i).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → nr ^ (-A) < gridDist q hq (Ξ t i).1 (Ξ t j).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
      nr ^ (-A') < gridDist q hq (Ξ t i).1 (Ξ t j).1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
      nr ^ (-A'') < gridDist q hq (Ξ t i).1 (Ξ t j).1)

theorem bad_le_three {side : Fin n → Fin q → ℕ} {m : ℕ}
    {Y : ℝ → Config d n → Config d n} {S : Set (Config d n)}
    {acc : ℝ → Config d n → Fin n → Pos d}
    (hsurv : survivors s hq lam A A' A'' K δ T Csp N m side Y S acc)
    (hn : 0 < n) (hT : 0 ≤ T) (ν : Measure (Config d n))
    (Φ : ℝ → Phase d → Phase d) (ε : ℝ≥0∞) (R : ℝ) :
    let a := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
    ν {x | ¬ repGood s hq lam A A' A'' R K δ T Csp Φ N m side ε x} ≤
      ν Sᶜ + (ν {x | x ∈ S ∧ ε ≤ repError N side T Φ (fun t => Y t x)} +
        ν {x | x ∈ S ∧ (n : ℝ) ^ (2 * R) < ∫ t in (0 : ℝ)..T, lambdaValue hq a (Y t x)}) := by
  intro a
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  intro x hx
  by_cases h : x ∈ S
  · right
    by_contra he
    have hclose : repError N side T Φ (fun t => Y t x) < ε :=
      lt_of_not_ge fun hge => he (Or.inl ⟨h, hge⟩)
    have hΛ : (∫ t in (0 : ℝ)..T, lambdaValue hq a (Y t x)) ≤ (n : ℝ) ^ (2 * R) :=
      le_of_not_gt fun hg => he (Or.inr ⟨h, hg⟩)
    obtain ⟨spec, exc, hse, hcube, hsp, hex, hs⟩ := hsurv
    obtain ⟨h0, hder, hacc, hK, hA, hA', hA''⟩ := hs x h
    have hc (i) : ContinuousOn (fun t => Y t x i) (Icc 0 T) :=
      fun t ht => (hder i t ht).continuousWithinAt
    have hcont := ThClassStab.continuousOn_Lam hq (fun t => Y t x) (n := (n : ℝ)) (a := a)
      hc (by positivity : 0 < (n : ℝ) ^ (-A)) hA
    refine hx ⟨spec, exc, hse, hcube, hsp, hex, (fun t => Y t x), h0, hclose, ?_, hK, hA, hA', hA'',
      hcont.intervalIntegrable_of_Icc hT, hΛ⟩
    intro i t ht
    have hv := hder i t ht
    rw [hacc i t ht] at hv
    exact hv
  · exact Or.inl h

lemma power_small {nG : ℕ → ℕ} (hn : Tendsto (fun N => (nG N : ℝ)) atTop atTop)
    {u : ℝ} (hu : u < 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    Tendsto (fun N => ((nG N : ℝ≥0∞) ^ u) * C) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hu)).comp hn
  have h' : Tendsto (fun N => ENNReal.ofReal ((nG N : ℝ) ^ u)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal h
  have ht := ENNReal.Tendsto.mul_const h' (Or.inr hC)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with N hN
  change 0 < (nG N : ℝ) at hN
  have h0 := neg_pos.mpr hu
  rw [← neg_neg u, Real.rpow_neg hN.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hN _),
    ← ENNReal.ofReal_rpow_of_nonneg hN.le h0.le, ENNReal.ofReal_natCast, ENNReal.rpow_neg]
  simp


lemma threshold {ε D : ℝ≥0∞} (hε : 0 < ε) (hD : D ≠ ⊤) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (T : ℝ) :
    ∃ τ : ℝ≥0∞, τ ≠ 0 ∧ τ ≠ ⊤ ∧ ∀ᶠ N in atTop,
      (ENNReal.ofReal (e N * T) + τ) * D < ε := by
  have hfun : Tendsto (fun τ : ℝ≥0∞ => τ * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))) (Or.inr hD)
  have ha : ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0∞), 0 < τ := self_mem_nhdsWithin
  have hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0∞), τ < ⊤ := (gt_mem_nhds ENNReal.zero_lt_top : Iio ⊤ ∈ 𝓝 (0 : ℝ≥0∞)) |> mem_nhdsWithin_of_mem_nhds
  obtain ⟨τ, h1, h2, h3⟩ := ((hfun.eventually_lt_const hε).and (ha.and hb)).exists
  have ht : Tendsto (fun N => ENNReal.ofReal (e N * T)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (he.mul_const T)
  have hlim := ENNReal.Tendsto.mul_const (ht.add_const τ) (Or.inr hD)
  rw [zero_add] at hlim
  exact ⟨τ, (show 0 < τ from h2).ne', h3.ne, hlim.eventually_lt_const h1⟩

lemma scaled_bound_small {nG : ℕ → ℕ} (hn : Tendsto (fun N => (nG N : ℝ)) atTop atTop)
    {κ u : ℝ} (hu : κ + u < 0) {C D τ : ℝ≥0∞} (hC : C ≠ ⊤) (hD : D ≠ ⊤) (hτ : τ ≠ 0) :
    Tendsto (fun N => (nG N : ℝ≥0∞) ^ κ * (D * ((nG N : ℝ≥0∞) ^ u * C) / τ)) atTop (𝓝 0) := by
  have h := power_small hn hu (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hC) (ENNReal.inv_ne_top.mpr hτ))
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with N hN
  change 0 < (nG N : ℝ) at hN
  have h0 : (nG N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  rw [ENNReal.rpow_add _ _ h0 (ENNReal.natCast_ne_top _), div_eq_mul_inv]
  ac_rfl

end KineticRiesz.Pro.Class
