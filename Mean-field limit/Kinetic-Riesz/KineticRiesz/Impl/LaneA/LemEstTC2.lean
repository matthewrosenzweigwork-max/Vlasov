module

public import KineticRiesz.Impl.LaneA.LemEstHessEv
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Impl.LaneA.LemEstFlowMP
public import KineticRiesz.Impl.LaneA.LemEstInv
public import KineticRiesz.Impl.LaneA.LemEstTransport
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.OrbitExcess

/-!
# lem:est LE-9c (author A): the TC-2 export (th:class TC-2, source l.3970-4046, "The comparison flow")

`compFlow_tc2` has exactly the statement of the TC-2 interface v2 (Workers/A/shared/TC2_interface.v2.lean.txt,
sha256 d24f7158…): binders and quantifier prefix of the frozen `lem_est` up to `ζ`, constants `K δ Rb M B e N₀`
before `N` and `Ψ`, conjuncts (K), (R), (M), (P), (I), (H), (D), (Φ), (Q0). The P-1 fit probe checks this
statement against the interface text.

Assembly (all inputs gated, axioms std):
- (K), (R), (M): `LemEstCloseEv.compFlow_KRM_ev`.
- (P): `LemEstFlowMP.compFlow_measurePreserving`. (I): `LemEstInv.compDens_rot_invariant`.
- (H): `LemEstHessEv.compFlow_hess_ev` (uniform `B`, 9b-4). (D): `LemEstTransport.compFlow_transport`.
- (Φ): `LemEstCloseEv.compFlow_close_ev` for the reference `Φ_ref` of `IsCompCutoff` on `[0, T_*]`; every `Φ` in the
  `T`-class equals `Φ_ref` on `[0, T]` (`rieszCharSol_mono`, `rieszCharSol_eqOn_of_bump`), so `e` is chosen before `Φ`.
- (Q0): `LemEstCloseQ0.compDens_eq_push_of_q_eq_zero` (for `q = 0`) and the same identification of `Φ t`.
- `T_* < 0`: every time interval is empty; `K = ∅`.
The premises `hp`, `horb`, `hextra` belong to the frozen binder prefix and are not needed for this conjunct.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneA.LemEstTC2

open KineticRiesz KineticRiesz.LaneF

open Classical in
/-- **TC-2 (l.3970-4046)**: uniform properties of the comparison flow of eq:multi. -/
theorem compFlow_tc2 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ (K : Set (Pos d)) (δ Rb M B : ℝ) (e : ℕ → ℝ) (N₀ : ℕ),
      IsCompact K ∧ 0 < δ ∧ (∀ x ∈ K, ζ x = 1 ∧ ∀ l, δ ≤ planeRadius q hq l x) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N),
        (∀ t ∈ Icc (0 : ℝ) Tst,
          (∀ y : Phase d, compDens f₀ Ψ i t y ≠ 0 → y.1 ∈ K ∧ ‖y‖ ≤ Rb) ∧
          (∀ y : Phase d, compDens f₀ Ψ i t y ≤ M) ∧
          IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) ∧
          (∀ (α : Fin q → ℝ) (y : Phase d),
            compDens f₀ Ψ i t (phaseRotation q hq α y) = compDens f₀ Ψ i t y) ∧
          ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)} ∧
          (∀ z : Phase d, 0 < h (Ψ i t 0 z) → ∀ k : ℕ, k ≤ 2 →
            ‖iteratedFDeriv ℝ k (fun z' => h (Ψ i t 0 z')) z‖ ≤ B) ∧
          ∀ z : Phase d,
            HasFDerivWithinAt (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2))
              ((fderiv ℝ (fun z' => h (Ψ i t 0 z')) z).comp
                  (ContinuousLinearMap.snd ℝ ℝ (Phase d)) -
                (ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight
                  (fderiv ℝ (fun z' => h (Ψ i t 0 z')) z
                    (z.2, ζ z.1 • selfForce s q hq N (side N i) z.1 +
                      compField s f₀ (gridWeight N (side N)) Ψ t z.1)))
              (Icc (0 : ℝ) Tst ×ˢ univ) (t, z)) ∧
        ∀ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ → ∀ t ∈ Icc (0 : ℝ) T,
          (∀ z : Phase d, f₀ z ≠ 0 → ‖Ψ i 0 t z - Φ t z‖ ≤ e N) ∧
          (q = 0 → densMeas (compDens f₀ Ψ i t) = pushDensity f₀ Φ t) := by
  intro Tst hTT hTst ζ hζ
  by_cases hT0 : Tst < 0
  · refine ⟨∅, 1, 0, 0, 0, fun _ => 0, 0, isCompact_empty, one_pos, fun x hx => hx.elim,
      tendsto_const_nhds, fun N _ Ψ _ i => ⟨fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT0),
      fun Φ _ t ht => absurd (ht.1.trans (ht.2.trans hTT.le)) (not_le.2 hT0)⟩⟩
  push Not at hT0
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φr, hΦr, -⟩ := hζ'
  obtain ⟨K, δ, Rb, Mb, N₁, hK, hδ, hKζ, hKRM⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hs hbump hTst hT0 hζ
    (d - q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨eΦ, N₂, heΦ, hclose⟩ := LemEstCloseEv.compFlow_close_ev hd hs0 hs hbump hTst hT0 hΦr hζ
    (d - q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨B, N₃, hH⟩ := LemEstHessEv.compFlow_hess_ev hd hs0 hs hbump hTst hT0 hζ
    (d - q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
  have hQ : ∃ N₄ : ℕ, q = 0 → ∀ N : ℕ, N₄ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, densMeas (compDens f₀ Ψ i t) = pushDensity f₀ Φr t := by
    by_cases hq0 : q = 0
    · obtain ⟨N₄, h4⟩ := LemEstCloseQ0.compDens_eq_push_of_q_eq_zero hd hs0 hs hq0 hbump hTst hT0 hΦr hζ
        β η lam nG side (fun hq => (hgrid hq).2) hgrid0
      exact ⟨N₄, fun _ => h4⟩
    · exact ⟨0, fun h0 => absurd h0 hq0⟩
  obtain ⟨N₄, hQ⟩ := hQ
  refine ⟨K, δ, Rb, Mb, B, eΦ, max (max N₁ N₂) (max N₃ N₄), hK, hδ, hKζ, heΦ,
    fun N hN Ψ hΨ i => ⟨fun t ht => ?_, fun Φ hΦ t ht => ?_⟩⟩
  · have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    exact ⟨(hKRM N hN1 Ψ hΨ i t ht).1, (hKRM N hN1 Ψ hΨ i t ht).2,
      (LemEstFlowMP.compFlow_measurePreserving hd1 hs0 hsd1 hbump hζ hΨ i t ht).2.2,
      LemEstInv.compDens_rot_invariant hd1 hs0 hsd1 hbump hζ hΨ i t ht,
      (hH N hN3 Ψ hΨ i t ht).1, (hH N hN3 Ψ hΨ i t ht).2,
      fun z => LemEstTransport.compFlow_transport hd1 hs0 hsd1 hbump hζ hΨ i ht z⟩
  · have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hTs : T ≤ Tst := hTT.le
    have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTs⟩
    have heq : Φ t = Φr t := KineticRiesz.LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hbump hΦ
      (KineticRiesz.LaneA.rieszCharSol_mono hΦr hTs) t ht
    refine ⟨fun z _ => ?_, fun hq0 => ?_⟩
    · rw [heq, norm_sub_rev]
      exact hclose N hN2 Ψ hΨ i t ht' z
    · rw [hQ hq0 N hN4 Ψ hΨ i t ht', pushDensity, pushDensity, heq]

end KineticRiesz.Impl.LaneA.LemEstTC2
