module
public import KineticRiesz.Pro.ClassBoundary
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

theorem grid_hit {σ : Config d n → ℝ} {V : ℝ}
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2)) (z : Config d n)
    (hs : 0 < σ z) (hT : σ z ≤ T)
    (hD : ∀ t ∈ Ioo 0 (σ z), ∀ i, ∃ v, HasDerivAt (fun u => (Y u z i).1) v t ∧ ‖v‖ ≤ V)
    {P : Finset (Fin n × Fin n)} {p : Fin n × Fin n} {δ : ℝ}
    (hp : p ∈ P) (hh : gridDist q hq (Y (σ z) z p.1).1 (Y (σ z) z p.2).1 ≤ δ) :
    z ∈ pairExit hq P Y σ T (2*V) δ := by
  refine Or.inr ⟨hs,hT,p,hp,hh,fun a ha u hu => ?_⟩
  have hl (i) : dist (Y a z i).1 (Y u z i).1 ≤ V * |a-u| := by
    rw [dist_eq_norm]
    exact pathLip (f := fun v => (Y v z i).1) hs
      ((continuous_apply i).comp (hY.comp (continuous_id.prodMk continuous_const))).fst
      (fun t ht => hD t ht i) ha hu
  have h := (lipschitzWith_gridDist q hq).dist_le_mul
    ((Y a z p.1).1,(Y a z p.2).1) ((Y u z p.1).1,(Y u z p.2).1)
  rw [Real.dist_eq,Prod.dist_eq,NNReal.coe_ofNat] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (max_le (hl _) (hl _)) zero_le_two)

def LocalBounds (Y : ℝ → Config d n → Config d n)
    (H : ℝ → Fin n → Config d n → ℝ) (Q : ℝ → Config d n → ℝ)
    (L V t : ℝ) (z : Config d n) : Prop :=
  (∀ i, ∃ v, HasDerivAt (fun u => (Y u z i).1) v t ∧ ‖v‖ ≤ V) ∧
  (∀ i, ∃ v, HasDerivAt (fun u => H u i (Y u z)) v t ∧ |v| ≤ L) ∧
  (∃ v, HasDerivAt (fun u => Q u (Y u z)) v t ∧ |v| ≤ L)

theorem boundary_hit {σ : Config d n → ℝ} {V : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hY0 : ∀ z, Y 0 z = z)
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2))
    (hH : ∀ i, Continuous (fun p : ℝ × Config d n => H p.1 i p.2))
    (hQ : Continuous (Function.uncurry Q))
    (z : Config d n) (hs : 0 ≤ σ z) (hT : σ z ≤ T)
    (hD : ∀ t ∈ Ioo 0 (σ z), LocalBounds Y H Q L V t z)
    (hstop : ¬ pathRegion hq Pairs ρ H Q b r (σ z) (Y (σ z) z)) :
    z ∈ movingExit Y σ H Q T L b r ∨
      ∃ j, z ∈ pairExit hq (Pairs j) Y σ T (2*V) (ρ j) := by
  unfold pathRegion onGrid at hstop
  have hfail : (∃ j, ∃ p ∈ Pairs j, gridDist q hq (Y (σ z) z p.1).1 (Y (σ z) z p.2).1 ≤ ρ j) ∨
      (∃ i, H (σ z) i (Y (σ z) z) ≤ b) ∨ r ≤ |Q (σ z) (Y (σ z) z)| := by
    by_contra! h
    exact hstop ⟨h.1,h.2.1,h.2.2⟩
  rcases hs.eq_or_lt with he|hs
  · rw [← he,hY0] at hfail
    rcases hfail with ⟨j,p,hp,hh⟩|⟨i,hi⟩|hh
    · exact Or.inr ⟨j,Or.inl ⟨p,hp,hh⟩⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i,hi.trans (by linarith)⟩))
    · exact Or.inl (Or.inl (Or.inr (show r/2 < |Q 0 z| from by linarith)))
  have hc : Continuous (fun t => (t,Y t z)) :=
    continuous_id.prodMk (hY.comp (continuous_id.prodMk continuous_const))
  rcases hfail with ⟨j,p,hp,hh⟩|⟨i,hi⟩|hh
  · exact Or.inr ⟨j,grid_hit hY z hs hT (fun t ht => (hD t ht).1) hp hh⟩
  · exact Or.inl (Or.inr ⟨hs,hT,Or.inl ⟨i,hi,fun _ ha _ hu =>
      pathLip (f := fun u => H u i (Y u z)) hs ((hH i).comp hc)
        (fun t ht => (hD t ht).2.1 i) ha hu⟩⟩)
  · exact Or.inl (Or.inr ⟨hs,hT,Or.inr ⟨hh,fun _ ha _ hu =>
      pathLip (f := fun u => Q u (Y u z)) hs (hQ.comp hc)
        (fun t ht => (hD t ht).2.2) ha hu⟩⟩)

#print axioms boundary_hit
end KineticRiesz.Pro.Class
