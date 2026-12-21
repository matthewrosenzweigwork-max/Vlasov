module
public import KineticRiesz.Pro.ClassRate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {J : Type*} [Fintype J] {Pairs : J → Finset (Fin n × Fin n)}
    {Y : ℝ → Config d n → Config d n} {H : ℝ → Fin n → Config d n → ℝ}
    {Q : ℝ → Config d n → ℝ} {T b r l L : ℝ} {ρ : J → ℝ}

/-- The boundary is exactly the complement of the strict versions of
the distance, score and correction tests. -/
theorem region_stop {c V : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hb : 0 < b) (hr : 0 < r) (hl : 0 ≤ L)
    (hY0 : ∀ z, Y 0 z = z)
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2))
    (hH : ∀ i, Continuous (fun p : ℝ × Config d n => H p.1 i p.2))
    (hQ : Continuous (Function.uncurry Q))
    {G U : ℝ → Config d n → ℝ}
    (hG : ∀ t x, (∀ i, b < H t i x) → G t x = ∏ i, c * Real.exp (-1 / H t i x))
    (hu : ∀ t ∈ Icc 0 T, ∀ x, pathRegion hq Pairs ρ H Q b r t x → 0 ≤ U t x)
    (hd : ∀ t ∈ Ioo 0 T, ∀ z, pathRegion hq Pairs ρ H Q b r t (Y t z) →
      LocalBounds Y H Q L V t z ∧
      ∃ v, HasDerivAt (fun u => Real.log (G u (Y u z)) + Q u (Y u z)) v t ∧ |v| ≤ U t (Y t z)) :
    ∃ (σ : Config d n → ℝ) (D : ℝ → Config d n → ℝ),
      Measurable σ ∧ Measurable (fun p : Config d n × ℝ => D p.2 p.1) ∧
      (∀ z, IntervalIntegrable (fun t => D t z) volume 0 T) ∧
      (∀ z, ∀ t ∈ Icc 0 T, σ z ≤ t → D t z = 0 ∧ 0 ≤ accum D t z) ∧
      (∀ z, ∀ t ∈ Icc 0 T, t < σ z → pathRegion hq Pairs ρ H Q b r t (Y t z) ∧
        D t z ≤ U t (Y t z) ∧ accum D t z < r ∧
        0 < G 0 z ∧ 0 < G t (Y t z) ∧ |Q 0 z| ≤ r ∧
        ∃ A, Real.log (G 0 z / G t (Y t z)) = Q t (Y t z) - Q 0 z - A ∧ |A| ≤ accum D t z) ∧
      ∀ z, σ z ≤ T → r ≤ accum D T z ∨ z ∈ movingExit Y σ H Q T L b r ∨
        ∃ j, z ∈ pairExit hq (Pairs j) Y σ T (2*V) (ρ j) := by
  let F := fun z t => safeLog H Q c b t (Y t z)
  let B := {p : ℝ × Config d n | pathRegion hq Pairs ρ H Q b r p.1 (Y p.1 p.2)}ᶜ
  let M := n * (L / b^2) + L
  have hM : 0 ≤ M := by unfold M; positivity
  have ho := open_region hq Pairs ρ hY hH hQ b r
  have hg (t z) : (t,z) ∉ B ↔ pathRegion hq Pairs ρ H Q b r t (Y t z) :=
    notMem_compl_iff
  have hv : ∀ t ∈ Ioo 0 T, ∀ z, (t,z) ∉ B →
      ∃ v, HasDerivAt (F z) v t ∧ |v| ≤ M ∧ |v| ≤ U t (Y t z) := by
    intro t ht z hz
    have hz' := (hg t z).mp hz
    obtain ⟨hl',v,hv,hv'⟩ := hd t ht z hz'
    have he : HasDerivAt (F z) v t := by
      refine hv.congr_of_eventuallyEq ?_
      have hmap : Continuous (fun u : ℝ => (u,z)) := continuous_id.prodMk continuous_const
      filter_upwards [hmap.continuousAt (ho.mem_nhds (x := (t,z)) hz')] with u hu'
      have hu : pathRegion hq Pairs ρ H Q b r u (Y u z) := hu'
      exact (safeLog_eq hb hc hG hu.2.1).2
    exact ⟨v,he,safeLog_bound hb hz'.2.1 hl' he,hv'⟩
  obtain ⟨σ,D,hσ,h0,hm,hi,hzero,hpre,hex⟩ :=
    first_change (F := F) hT B ho.isClosed_compl (safeLog_cont hb hY hH hQ) hM
      (fun t z => U t (Y t z)) (fun t ht z hz => hu t ht _ ((hg t z).mp hz)) hv r
  refine ⟨σ,D,hσ,hm,hi,hzero,fun z t ht hs => ?_,fun z hz => ?_⟩
  · obtain ⟨hB,hD,hR,hA⟩ := hpre z t ht hs
    have ht' := (hg t z).mp hB
    have hzr := (hg 0 z).mp (hpre z 0 ⟨le_rfl,hT⟩ (ht.1.trans_lt hs)).1
    rw [hY0] at hzr
    obtain ⟨hz0,he0⟩ := safeLog_eq (Q := Q) hb hc hG hzr.2.1
    obtain ⟨hzt,het⟩ := safeLog_eq (Q := Q) hb hc hG ht'.2.1
    refine ⟨ht',hD,hR,hz0,hzt,hzr.2.2.le,F z t - F z 0,?_,hA⟩
    unfold F
    rw [hY0,he0,het,Real.log_div hz0.ne' hzt.ne']
    ring
  · rcases hex z hz with hb' | h
    · right
      refine boundary_hit hb hr hY0 hY hH hQ z (h0 z) hz ?_ hb'
      intro t ht
      have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_le hz⟩
      exact (hd t ht' z ((hg t z).mp (hpre z t (Ioo_subset_Icc_self ht') ht.2).1)).1
    · exact Or.inl h

#print axioms region_stop
end KineticRiesz.Pro.Class
