module

public import KineticRiesz.Pro.PropTop
public import KineticRiesz.Pro.PropExchange

/-! # Reduction to the two averaged field terms, lines 7511–7521
The same phase map is used throughout the time integral. In the packet proof it
is the terminal inverse written as ξ ↦ (ξ,W(ξ,y)). No time-dependent choice of
inverse enters the Fubini argument. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz
open KineticRiesz.Impl.LaneSF.Packet.TopOrder

variable {d m : ℕ} {P V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace P] {τ T lam s : ℝ}

theorem project_exchange {R A D : ℝ → P → V}
    {Γ : ℝ → P → (V →L[ℝ] V)} {X : P → V} {U : Pos d → P} {b : Pos d → V →L[ℝ] ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) (h1 : T < 1)
    (hb : Continuous b) (hb' : HasCompactSupport b) (hU : Continuous U)
    (hΓ : ContinuousOn (fun q : ℝ × P => Γ q.1 q.2) (Icc 0 τ ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × P => R q.1 q.2) (Icc 0 T ×ˢ univ))
    (hA : ContinuousOn (fun q : ℝ × P => A q.1 q.2) (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn (fun q : ℝ × P => D q.1 q.2) (Icc 0 T ×ˢ univ))
    (hX : ∀ p, X p = lam • ∫ u in (0 : ℝ)..τ, (1-u)^(s-2) • Γ u p (R u p + (A u p + D u p))) :
    (∫ ξ, b ξ (X (U ξ))) =
      lam * ((∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ u (U ξ) (R u (U ξ)))) +
        ((∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ u (U ξ) (A u (U ξ)))) +
         ∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ u (U ξ) (D u (U ξ))))) := by
  have ha : ContinuousOn (fun u => (1-u)^(s-2)) (Icc 0 τ) := by
    refine (continuousOn_const.sub continuousOn_id).rpow_const ?_
    intro u hu
    exact Or.inl (sub_ne_zero.mpr ((hu.2.trans hτ.2).trans_lt h1).ne')
  have hj (B : ℝ → P → V) (hB : ContinuousOn (fun q : ℝ × P => B q.1 q.2) (Icc 0 T ×ˢ univ)) :
      ContinuousOn (Function.uncurry (fun u ξ => Γ u (U ξ) (B u (U ξ)))) (Icc 0 τ ×ˢ univ) :=
    (hΓ.clm_apply (hB.mono (prod_mono (Icc_subset_Icc_right hτ.2) (Subset.refl _)))).comp
      (continuous_fst.prodMk (hU.comp continuous_snd)).continuousOn (fun q hq => ⟨hq.1,mem_univ _⟩)
  simp only [hX,map_add]
  exact exchange_three hτ.1 ha hb hb' (hj R hR) (hj A hA) (hj D hD)

/-- Fubini for the representation returned by `top_variation`. -/
theorem top_exchange {Y : ℝ → Phase d → Pos d} {E : ℝ → Pos d → Pos d}
    {Γ : ℝ → ℝ → Phase d → (TopPair d m →L[ℝ] TopPair d m)}
    {A₁ : ℝ → Phase d → (FTen d m →L[ℝ] TopPair d m)}
    {A₂ : ℝ → Phase d → (FTen d (m+1) →L[ℝ] TopPair d m)}
    {R : ℝ → Phase d → TopPair d m}
    {U : Pos d → Phase d} {b : Pos d → TopPair d m →L[ℝ] ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) (h1 : T < 1)
    (hb : Continuous b) (hb' : HasCompactSupport b) (hU : Continuous U)
    (hYc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 T ×ˢ univ))
    (hEc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 T ×ˢ univ))
    (hIE : ∀ t ∈ Icc (0 : ℝ) T, ∀ p : Phase d, topPair m Y t p = lam • ∫ v in (0 : ℝ)..t,
      (1 - v) ^ (s - 2) • Γ t v p (R v p + (A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) +
      A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p)))))
    (hΓc : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × Phase d => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
      {q : ℝ × ℝ × Phase d | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ T})
    (hA₁c : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₁ q.1) q.2) (Icc 0 T ×ˢ univ))
    (hA₂c : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₂ q.1) q.2) (Icc 0 T ×ˢ univ))
    (hRc : ContinuousOn (fun q : ℝ × Phase d => R q.1 q.2) (Icc 0 T ×ˢ univ)) :
    (∫ ξ, b ξ (topPair m Y τ (U ξ))) =
      lam * ((∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ) (R u (U ξ)))) +
        ((∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ)
          (A₁ u (U ξ) (iteratedFDeriv ℝ m (E u) (Y u (U ξ)))))) +
         ∫ u in (0 : ℝ)..τ, (1-u)^(s-2) * ∫ ξ, b ξ (Γ τ u (U ξ)
          (A₂ u (U ξ) (iteratedFDeriv ℝ (m+1) (E u) (Y u (U ξ))))))) := by
  have hΓ : ContinuousOn (fun q : ℝ × Phase d => Γ τ q.1 q.2) (Icc 0 τ ×ˢ univ) :=
    (cont_zero (hΓc 0 (by decide))).comp (continuousOn_const.prodMk continuousOn_id)
      (fun q hq => ⟨hq.1.1, hq.1.2, hτ.2⟩)
  have hY := cont_zero (hYc 0)
  exact project_exchange (X := topPair m Y τ) (Γ := Γ τ) (R := R)
    (A := fun u p => A₁ u p (iteratedFDeriv ℝ m (E u) (Y u p)))
    (D := fun u p => A₂ u p (iteratedFDeriv ℝ (m+1) (E u) (Y u p)))
    hτ h1 hb hb' hU hΓ hRc (field_comp_cont hY (hEc m) (hA₁c 0 (by decide)))
    (field_comp_cont hY (hEc (m+1)) (hA₂c 0 (by decide))) (hIE τ hτ)

#print axioms top_exchange
end KineticRiesz.Pro.Propagator
end
