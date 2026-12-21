module

public import KineticRiesz.Pro.Propagator
public import KineticRiesz.Impl.LaneSF.Packet.TopOrder

/-! # Variation of constants for the two top phase derivatives (lines 7455–7512)
This applies the propagator theorem to the coefficients supplied by
`topOrder_holds`, with both top field derivatives kept inside the integral. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneSF.Packet.TopOrder
open scoped ContDiff

theorem cont_zero {P A X : Type} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {s : Set X} {f : X → P → A} {x : X → P}
    (h : ContinuousOn (fun q => iteratedFDeriv ℝ 0 (f q) (x q)) s) :
    ContinuousOn (fun q => f q (x q)) s :=
  ((continuousMultilinearCurryFin0 ℝ P A).continuous.comp_continuousOn h).congr
    fun q _ => by simp [iteratedFDeriv_zero_eq_comp]

theorem field_comp_cont {d m j : ℕ} {T : ℝ}
    {Y : ℝ → Phase d → Pos d} {E : ℝ → Pos d → Pos d}
    {A : ℝ → Phase d → (FTen d j →L[ℝ] TopPair d m)}
    (hY : ContinuousOn (fun q : ℝ × Phase d => Y q.1 q.2) (Icc 0 T ×ˢ univ))
    (hE : ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 T ×ˢ univ))
    (hA : ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ 0 (A q.1) q.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Phase d => A q.1 q.2 (iteratedFDeriv ℝ j (E q.1) (Y q.1 q.2)))
      (Icc 0 T ×ˢ univ) :=
  (cont_zero hA).clm_apply (hE.comp (continuousOn_fst.prodMk hY) (fun _ hq => ⟨hq.1,mem_univ _⟩))

theorem variation_apply {d m : ℕ} {T s lam : ℝ} {Y : ℝ → Phase d → Pos d} {E : ℝ → Pos d → Pos d}
    {L : ℝ → Phase d → (TopPair d m →L[ℝ] TopPair d m)}
    {Γ : ℝ → ℝ → Phase d → (TopPair d m →L[ℝ] TopPair d m)}
    {A₁ : ℝ → Phase d → (FTen d m →L[ℝ] TopPair d m)}
    {A₂ : ℝ → Phase d → (FTen d (m + 1) →L[ℝ] TopPair d m)}
    {R : ℝ → Phase d → TopPair d m}
    (hYc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 T ×ˢ univ))
    (hEc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 T ×ˢ univ))
    (hA₁c : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₁ q.1) q.2) (Icc 0 T ×ˢ univ))
    (hA₂c : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₂ q.1) q.2) (Icc 0 T ×ˢ univ))
    (hRc : ContinuousOn (fun q : ℝ × Phase d => R q.1 q.2) (Icc 0 T ×ˢ univ))
    (hIE : ∀ u ∈ Icc (0 : ℝ) T, ∀ p : Phase d, topPair m Y u p = lam • ∫ v in (0 : ℝ)..u,
      (u - v) • ((1 - v) ^ (s - 2) • (L v p (topPair m Y v p) + R v p +
      A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) + A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p)))))
    (hVar : ∀ p : Phase d, ∀ X F : ℝ → TopPair d m, ContinuousOn X (Icc 0 T) → ContinuousOn F (Icc 0 T) →
      (∀ t ∈ Icc (0 : ℝ) T, X t = lam • ∫ v in (0 : ℝ)..t, (t-v) • ((1-v)^(s-2) • (L v p (X v) + F v))) →
      ∀ t ∈ Icc (0 : ℝ) T, X t = lam • ∫ v in (0 : ℝ)..t, (1-v)^(s-2) • Γ t v p (F v)) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ p : Phase d, topPair m Y u p = lam • ∫ v in (0 : ℝ)..u,
      (1 - v) ^ (s - 2) • Γ u v p (R v p + (A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) +
      A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p)))) := by
  intro u hu p
  have hp : MapsTo (fun t => (t,p)) (Icc (0 : ℝ) T) (Icc 0 T ×ˢ univ) :=
    fun t ht => ⟨ht,mem_univ _⟩
  have hc : ContinuousOn (fun t : ℝ => (t,p)) (Icc 0 T) := continuousOn_id.prodMk continuousOn_const
  have hY := cont_zero (hYc 0)
  have hF : ContinuousOn (fun v => R v p + (A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) +
      A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p)))) (Icc 0 T) :=
    (hRc.add ((field_comp_cont hY (hEc m) (hA₁c 0 (by decide))).add
    (field_comp_cont hY (hEc (m+1)) (hA₂c 0 (by decide))))).comp hc hp
  have hX : ContinuousOn (fun t => topPair m Y t p) (Icc 0 T) :=
    ((hYc m).prodMk (hYc (m+1))).comp hc hp
  refine hVar p _ _ hX hF ?_ u hu
  intro t ht
  simpa only [add_assoc] using hIE t ht p

/-- Exact variation formula for the actual top pair, with both initial derivatives
of the propagator bounded uniformly after division by the time difference. -/
theorem top_variation (d m : ℕ) :
  8 ≤ m → ∀ K₀ : ℝ, ∃ C B c₀ : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < c₀ ∧
    ∀ (s δ M lam ustar : ℝ) (Y : ℝ → Phase d → Pos d) (E : ℝ → Pos d → Pos d),
      0 < ustar → ustar < 1 → δ < s → |lam| * M / (s - δ) ≤ c₀ →
      (∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (E u)) →
      (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn (m - 1) (M * (1 - u) ^ (-δ)) (E u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 ustar ×ˢ univ)) →
      (∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (Y u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 ustar ×ˢ univ)) →
      (∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc 0 ustar) ∧ Y 0 p = p.1 ∧
        derivWithin (fun u => Y u p) (Icc 0 ustar) 0 = p.2 ∧
        ∀ u ∈ Icc (0 : ℝ) ustar, derivWithin (derivWithin (fun u => Y u p) (Icc 0 ustar)) (Icc 0 ustar) u =
          lam • ((1 - u) ^ (s - 2) • E u (Y u p))) →
      (∀ u ∈ Icc (0 : ℝ) ustar, ∀ (p : Phase d) (i : ℕ), 1 ≤ i → i ≤ m - 1 → ‖iteratedFDeriv ℝ i (Y u) p‖ ≤ K₀) →
      ∃ (Γ : ℝ → ℝ → Phase d → (TopPair d m →L[ℝ] TopPair d m))
        (A₁ : ℝ → Phase d → (FTen d m →L[ℝ] TopPair d m))
        (A₂ : ℝ → Phase d → (FTen d (m + 1) →L[ℝ] TopPair d m))
        (R : ℝ → Phase d → TopPair d m),
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : Phase d, topPair m Y u p = lam • ∫ v in (0 : ℝ)..u,
            (1 - v) ^ (s - 2) • Γ u v p (R v p + (
              A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) + A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p))))) ∧
        (∀ v ∈ Icc (0 : ℝ) ustar, ∀ u ∈ Icc v ustar, CkBOn 2 (B * (u-v)) (Γ u v)) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : Phase d, ‖R u p‖ ≤ C * M * (1 - u) ^ (-δ)) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn 2 C (A₁ u) ∧ CkBOn 2 C (A₂ u)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × Phase d => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
          {q : ℝ × ℝ × Phase d | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ ustar}) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₁ q.1) q.2) (Icc 0 ustar ×ˢ univ)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₂ q.1) q.2) (Icc 0 ustar ×ˢ univ)) ∧
        ContinuousOn (fun q : ℝ × Phase d => R q.1 q.2) (Icc 0 ustar ×ˢ univ)
    := by
  intro hm K₀
  let S := topOrder_holds d m hm K₀
  let C := S.choose
  have hC := S.choose_spec.1
  have hODE := S.choose_spec.2
  let Q := propagator_variation (Phase d) (TopPair d m) C hC
  let c₀ := Q.choose
  let B := Q.choose_spec.choose
  have hc := Q.choose_spec.choose_spec.1
  have hB := Q.choose_spec.choose_spec.2.1
  have hG := Q.choose_spec.choose_spec.2.2
  refine ⟨C,B,c₀,hC,hB,hc,?_⟩
  intro s δ M lam T Y E hT h1 hd hsm hEs hEb hEc hYs hYc hode hYb
  have H := hODE s δ M lam T Y E hT h1 hEs hEb hEc hYs hYc hode hYb
  let L := H.choose
  let A₁ := H.choose_spec.choose
  let A₂ := H.choose_spec.choose_spec.choose
  let R := H.choose_spec.choose_spec.choose_spec.choose
  have H₀ := H.choose_spec.choose_spec.choose_spec.choose_spec
  have hIE := H₀.1
  have hL := H₀.2.1
  have hR := H₀.2.2.1
  have hA := H₀.2.2.2.1
  have hLc := H₀.2.2.2.2.1
  have hA₁c := H₀.2.2.2.2.2.1
  have hA₂c := H₀.2.2.2.2.2.2.1
  have hRc := H₀.2.2.2.2.2.2.2
  have J := hG s δ M lam T L hT h1 hd hsm hL hLc
  let Γ := J.choose
  have hΓ := J.choose_spec.2.1
  have hΓc := J.choose_spec.2.2.1
  have hVar := J.choose_spec.2.2.2.2
  refine ⟨Γ,A₁,A₂,R,?_,hΓ,hR,hA,hΓc,hA₁c,hA₂c,hRc⟩
  exact variation_apply (A₁ := A₁) (A₂ := A₂) (L := L) (Γ := Γ) (R := R)
    (Y := Y) (E := E) (m := m) (s := s) (lam := lam) hYc hEc hA₁c hA₂c hRc hIE hVar

#print axioms top_variation
end KineticRiesz.Pro.Propagator
end
