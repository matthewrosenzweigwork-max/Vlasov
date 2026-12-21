module

public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.IsCompCutoff

/-!
# lem:est node 10e (lane P, helper S3 for lane A), source l.4109-4121 (D-E1, `angAvgForce` integrability)

Statement of record: `Workers/P/notes/LE10e_STATEMENT.lean.txt` (sha256 6cfda27e...). This is the conjunct
`∀ z, 0 < μ_{i,t}(z) → Integrable (y ↦ J(z.1, y.1)) μ_{j,t}` of lem_est's pair clause, for every `IsCompFlow` `Ψ`, `N ≥ N₀`,
`i ≠ j`, `t ∈ [0,T]`, with `N₀` from the TC-2 export `compFlow_tc2` (positions in `K` with radii `≥ δ`, velocities `≤ R_b`,
densities `≤ M`, unit mass) and the eq:gridJ moment bound `exists_angAvgForce_moment` (`r = 1`, `a < p`).
Provenance (reused unchanged): A's `compFlow_tc2` (LemEstTC2), A's `exists_angAvgForce_moment`, `kmBound_ne_top`,
`measurable_angAvgForce_right` (ThClassKernelMoment). Closure: no premises beyond the frozen binders.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

open Classical in
theorem le10e (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨CJ, Rr, hCJ, hRr, hJ⟩ :=
    KineticRiesz.Impl.LaneA.ThClass.exists_angAvgForce_moment d q s hs0 hq hp K hK δ hδ
  refine ⟨N₀, fun N hN0 Ψ hΨ i j _ t ht z hz => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hi := ((hN N hN0 Ψ hΨ i).1 t htT).1
  have hj := (hN N hN0 Ψ hΨ j).1 t htT
  obtain ⟨hjK, hjM, hjP, -⟩ := hj
  have hzK := (hi z hz.ne').1
  have hzδ := (hKζ z.1 hzK).2
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hmeas : Measurable (compDens f₀ Ψ j t) := (hreg j t htT).1.continuous.measurable
  have hM0 : 0 ≤ Mb := (KineticRiesz.Impl.LaneF.bump_nonneg hbump _).trans (hjM 0)
  have ha : (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * 1 < ((d - q : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
    linarith
  have hmom := hJ z.1 hzK hzδ Rb Mb 1 (compDens f₀ Ψ j t) hM0 hmeas hjM
    (fun y hy => (norm_snd_le y).trans (hjK y hy).2)
    (fun y hy => ⟨(hjK y hy).1, (hKζ y.1 (hjK y hy).1).2⟩) le_rfl ha
  have hfin := KineticRiesz.Impl.LaneA.ThClass.kmBound_ne_top d q CJ Rr Rb Mb
    (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) (le_refl (1 : ℝ))
    (m := densMeas (compDens f₀ Ψ j t) univ) (by rw [measure_univ]; exact ENNReal.one_ne_top)
  refine ⟨((KineticRiesz.Impl.LaneA.ThClass.measurable_angAvgForce_right s q hq z.1).comp
    measurable_fst).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfin)
  refine le_trans (le_of_eq ?_) hmom
  refine lintegral_congr fun y => ?_
  rw [Real.rpow_one, ofReal_norm]

end KineticRiesz.Impl.LaneP.LemEst
