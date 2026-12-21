module

public import KineticRiesz.Impl.LaneH.RemStab.ContDep
public import KineticRiesz.Impl.LaneH.Packet.FlowUniq

/-! # Global continuation and the characteristic flow of the packet

For the proof starting at line 7286. The continuation argument uses the
coupling-general version in RemStab.ContDep (D5). At time t we evaluate
the solution on the interval of radius |t|. Compatibility with any
larger interval follows from uniqueness on the smaller one, also at t = 0.
We apply the same argument to the flow of the resulting single solution.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric KineticRiesz
open scoped ContDiff

variable {d : ℕ}

theorem solution_congr_Icc {s κ a b : ℝ} {g : Phase d → ℝ}
    {f F : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ g a b f)
    (h₀ : (0 : ℝ) ∈ Icc a b) (he : ∀ t ∈ Icc a b, F t = f t) :
    IsSmoothRieszSol s κ g a b F := by
  have h : IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f := hf
  refine ⟨h.smooth.congr ?_, (he 0 h₀).trans h.initial, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, z⟩ ⟨ht, -⟩
    exact congrFun (he t ht) z
  · intro k L
    obtain ⟨C, hC⟩ := h.decay k L
    refine ⟨C, fun t ht => ?_⟩
    rw [he t ht]
    exact hC t ht
  · intro t ht
    rw [he t ht]
    exact h.density_integrable t ht
  · intro t ht
    rw [he t ht]
    exact h.force_integrable t ht
  · intro t ht z
    rw [he t ht]
    exact (h.equation t ht z).congr_of_mem (fun u hu => congrFun (he u hu) z) ht

theorem global_flow {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} {G : ℝ → Phase d → ℝ}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ g a b G) :
    ∃ Φ, ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s κ G a b Φ := by
  have h : ∀ r : ℝ, ∃ Ψ, IsSmoothCharFlow s κ G (-|r|) |r| Ψ := fun r =>
    G4b.exists_smoothCharFlow hs (hG _ _ (neg_nonpos.mpr (abs_nonneg r)) (abs_nonneg r))
      (neg_nonpos.mpr (abs_nonneg r)) (abs_nonneg r)
  choose Ψ hΨ using h
  let Φ := fun t : ℝ => Ψ t t
  refine ⟨Φ, fun a b ha hb => ?_⟩
  let r := max (-a) b
  have hra : -|r| ≤ a := by linarith [le_abs_self r, show -a ≤ r from le_max_left _ _]
  have hrb : b ≤ |r| := (le_max_right _ _).trans (le_abs_self r)
  have he : ∀ t ∈ Icc a b, Φ t = Ψ r t := by
    intro t ht
    have hle : |t| ≤ |r| := abs_le.mpr ⟨hra.trans ht.1, ht.2.trans hrb⟩
    have h₁ := neg_nonpos.mpr (abs_nonneg t)
    have h₂ := abs_nonneg t
    exact charFlow_eq hs (h₁.trans h₂) h₁ h₂ (hG _ _ h₁ h₂) (hΨ t)
      (G4b.IsSmoothCharFlow.restrict (hΨ r) (neg_le_neg hle) hle)
      t ⟨neg_abs_le _, le_abs_self _⟩
  have hΨr := G4b.IsSmoothCharFlow.restrict (hΨ r) hra hrb
  refine ⟨(hΨ 0).1, fun z t ht => ?_⟩
  rw [he t ht]
  exact (hΨr.2 z t ht).congr_of_mem (fun u hu => congrFun (he u hu) z) ht

theorem global_solution_of_bounds {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hbd : ∀ h : ℝ, 0 ≤ h → ∃ R B : ℝ,
      ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), -h ≤ a → a ≤ 0 → 0 ≤ b → b ≤ h →
        IsSmoothRieszSol s κ g a b f → ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) :
    ∃ (G : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), G 0 = g ∧
      ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ g a b G ∧
        (∀ f', IsSmoothRieszSol s κ g a b f' → ∀ t ∈ Icc a b, f' t = G t) ∧
        IsSmoothCharFlow s κ G a b Φ := by
  have huniq := ((KineticRiesz.Impl.LaneA.lem_local s hs g hg (Or.inl ⟨hgs, hgc⟩)).1 κ).2
  have h : ∀ r : ℝ, ∃ F, IsSmoothRieszSol s κ g (-|r|) |r| F := fun r =>
    RemStab.exists_of_bounds hs hg hgs hgc (neg_nonpos.mpr (abs_nonneg r))
      (abs_nonneg r) (hbd _ (abs_nonneg r))
  choose F hF using h
  let G := fun t : ℝ => F t t
  have hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ g a b G := by
    intro a b ha hb
    let r := max (-a) b
    have hra : -|r| ≤ a := by linarith [le_abs_self r, show -a ≤ r from le_max_left _ _]
    have hrb : b ≤ |r| := (le_max_right _ _).trans (le_abs_self r)
    refine solution_congr_Icc (G4b.IsSmoothRieszSol.restrict (hF r) hra hrb) ⟨ha, hb⟩ ?_
    intro t ht
    have hle : |t| ≤ |r| := abs_le.mpr ⟨hra.trans ht.1, ht.2.trans hrb⟩
    exact huniq _ _ (neg_nonpos.mpr (abs_nonneg t)) (abs_nonneg t) _ _ (hF t)
      (G4b.IsSmoothRieszSol.restrict (hF r) (neg_le_neg hle) hle)
      t ⟨neg_abs_le _, le_abs_self _⟩
  obtain ⟨Φ, hΦ⟩ := global_flow hs hG
  have hzero : IsSmoothRieszSolExt s κ (fun _ _ => 0) g 0 0 G := hG 0 0 le_rfl le_rfl
  exact ⟨G, Φ, hzero.initial, fun a b ha hb => ⟨hG _ _ ha hb,
    fun f' hf' => huniq _ _ ha hb f' G hf' (hG _ _ ha hb), hΦ _ _ ha hb⟩⟩

#print axioms solution_congr_Icc
#print axioms global_flow
#print axioms global_solution_of_bounds

end KineticRiesz.Impl.LaneH.Packet
