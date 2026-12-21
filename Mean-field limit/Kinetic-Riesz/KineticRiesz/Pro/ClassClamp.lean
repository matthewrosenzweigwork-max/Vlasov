module
public import KineticRiesz.Pro.ClassRegion
public import KineticRiesz.Pro.ClassHeight
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

variable {J : Type*} [Fintype J] {Pairs : J → Finset (Fin n × Fin n)}
    {Y : ℝ → Config d n → Config d n} {H : ℝ → Fin n → Config d n → ℝ}
    {ρ : J → ℝ}

theorem moving_unclamp (hT : 0 ≤ T) {σ : Config d n → ℝ} {z : Config d n}
    (hz : z ∈ movingExit Y σ (fun t => H (clampT T t)) (fun t => Q (clampT T t)) T L b r) :
    z ∈ movingExit Y σ H Q T L b r := by
  rcases hz with hx|⟨h₀,hσ,hx⟩
  · simp only [clampT_of_mem (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] at hx
    exact Or.inl hx
  refine Or.inr ⟨h₀,hσ,?_⟩
  simp only [clampT_of_mem (show σ z ∈ Icc 0 T from ⟨h₀.le,hσ⟩)] at hx
  have hs : Icc 0 (σ z) ⊆ Icc 0 T := Icc_subset_Icc_right hσ
  rcases hx with ⟨i,h,hi⟩|⟨h,hi⟩
  · refine Or.inl ⟨i,h,fun a ha u hu => ?_⟩
    simpa only [clampT_of_mem (hs ha),clampT_of_mem (hs hu)] using hi a ha u hu
  · refine Or.inr ⟨h,fun a ha u hu => ?_⟩
    simpa only [clampT_of_mem (hs ha),clampT_of_mem (hs hu)] using hi a ha u hu

theorem clamped_deriv {g : ℝ → ℝ → ℝ} {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) T)
    (hd : HasDerivAt (fun u => g u u) v t) :
    HasDerivAt (fun u => g (clampT T u) u) v t := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  rw [clampT_of_mem hu]

theorem region_stop_on {c V : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hb : 0 < b) (hr : 0 < r) (hl : 0 ≤ L)
    (hY0 : ∀ z, Y 0 z = z)
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2))
    (hH : ∀ i, ContinuousOn (fun p : ℝ × Config d n => H p.1 i p.2) (Icc 0 T ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ univ))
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

  let H' := fun t => H (clampT T t)
  let Q' := fun t => Q (clampT T t)
  let G' := fun t => G (clampT T t)
  have he (t) (ht : t ∈ Icc (0:ℝ) T) (x) :
      pathRegion hq Pairs ρ H' Q' b r t x ↔ pathRegion hq Pairs ρ H Q b r t x := by
    simp only [pathRegion,H',Q',clampT_of_mem ht]
  have hd' (t) (ht : t ∈ Ioo 0 T) z (hz : pathRegion hq Pairs ρ H' Q' b r t (Y t z)) :
      LocalBounds Y H' Q' L V t z ∧
      ∃ v, HasDerivAt (fun u => Real.log (G' u (Y u z)) + Q' u (Y u z)) v t ∧ |v| ≤ U t (Y t z) := by
    obtain ⟨⟨hv,hh,a,ha,ha'⟩,v,hv',hvb⟩ := hd t ht z ((he t (Ioo_subset_Icc_self ht) _).mp hz)
    refine ⟨⟨hv,fun i => ?_,a,clamped_deriv (g := fun r u => Q r (Y u z)) ht ha,ha'⟩,v,
      clamped_deriv (g := fun r u => Real.log (G r (Y u z)) + Q r (Y u z)) ht hv',hvb⟩
    obtain ⟨w,hw,hw'⟩ := hh i
    exact ⟨w,clamped_deriv (g := fun r u => H r i (Y u z)) ht hw,hw'⟩
  have hc' : Continuous (fun p : ℝ × Config d n => (clampT T p.1,p.2)) :=
    ((continuous_clampT T).comp continuous_fst).prodMk continuous_snd
  have hm (p : ℝ × Config d n) : (clampT T p.1,p.2) ∈ Icc 0 T ×ˢ univ := ⟨clampT_mem hT _,mem_univ _⟩
  obtain ⟨σ,D,hσ,hDm,hi,hzero,hpre,hex⟩ :=
    region_stop (G := G') (H := H') (Q := Q') (U := U) hT hc hb hr hl hY0 hY
      (fun i => (hH i).comp_continuous hc' hm) (hQ.comp_continuous hc' hm)
      (fun t => hG (clampT T t)) (fun t ht x hz => hu t ht x ((he t ht x).mp hz)) hd'
  refine ⟨σ,D,hσ,hDm,hi,hzero,fun z t ht hs => ?_,fun z hz => ?_⟩
  · obtain ⟨hreg,hh⟩ := hpre z t ht hs
    refine ⟨(he t ht _).mp hreg,?_⟩
    simpa only [G',Q',clampT_of_mem ht,clampT_of_mem (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] using hh
  · exact (hex z hz).imp_right (Or.imp_left (moving_unclamp hT))

#print axioms region_stop_on
end KineticRiesz.Pro.Class
