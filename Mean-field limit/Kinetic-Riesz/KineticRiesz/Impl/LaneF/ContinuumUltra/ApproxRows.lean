module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.SingleBump
public import KineticRiesz.Impl.LaneF.ContinuumUltra.DensityLoss
public import KineticRiesz.Impl.LaneE.X5cPath
public import KineticRiesz.Impl.LaneE.X5cTVAbove

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter Topology KineticRiesz.LaneF
open KineticRiesz.Impl.LaneE
open scoped ENNReal NNReal

variable {d q : ℕ}

/-- A family selected once, before the observation interval. -/
structure Minorants (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) (f₀ : Phase d → ℝ) where
  u : ℕ → Phase d → ℝ
  a : ℕ → ℝ
  bump : ∀ j, BumpForm q hq (u j)
  apos : ∀ j, 0 < a j
  ale : ∀ j, a j ≤ 1
  closeMass : ∀ j, 1 - loss j ≤ a j
  dominates : ∀ j, ∀ᵐ z, a j * u j z ≤ f₀ z
  flows : ∀ j, ENNReal.ofReal (horizon (rieszTMax s f₀) j) < smoothLifespanFwd s 1 (u j) ∧
    ∃ Ψ, IsRieszCharSol s (u j) (horizon (rieszTMax s f₀) j) Ψ ∧
      ∀ Θ, IsRieszCharSol s f₀ (horizon (rieszTMax s f₀) j) Θ →
        ∀ t ∈ Icc 0 (horizon (rieszTMax s f₀) j), ∀ z, ‖Θ t z - Ψ t z‖ ≤ loss j

theorem exists_minorants (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    {f₀ : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1/4) (hgt : (d : ℝ) - 2 < s)
    (htop : 0 < rieszTMax s f₀) :
    Nonempty (Minorants s q hq f₀) := by
  classical
  have h := fun j => C4.single_bump_with_lifespan hd hs0 hs hq hp hf horb hgt
    (horizon_pos htop j) (loss_pos j)
  choose u a hu hp' ha hc hdom hflow using h
  exact ⟨⟨u,a,hu,hp',fun j => (ha j).le,fun j => (hc j).le,hdom,
    fun j => hflow j (horizon_lt htop j)⟩⟩

theorem Minorants.minorant_props {s : ℝ} {hq : 2*q ≤ d} {f₀ : Phase d → ℝ}
    (G : Minorants s q hq f₀) (j : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => G.a j * G.u j z) ∧
      HasCompactSupport (fun z => G.a j * G.u j z) ∧
      (∀ α z, G.a j * G.u j (phaseRotation q hq α z) = G.a j * G.u j z) ∧
      (∀ z, 0 ≤ G.a j * G.u j z) ∧
      (∀ᵐ z, G.a j * G.u j z ≤ f₀ z) ∧ 0 < G.a j ∧
      (∫⁻ z, ENNReal.ofReal (G.a j * G.u j z)) = ENNReal.ofReal (G.a j) ∧
      BumpForm q hq (fun z => G.a j * G.u j z / G.a j) := by
  obtain ⟨hp, hcd, hcs⟩ := KineticRiesz.Pro.ThMain.bump_props (G.bump j)
  have hcd' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => G.a j * G.u j z) :=
    contDiff_const.mul hcd
  have hi : ∀ α z, G.u j (phaseRotation q hq α z) = G.u j z :=
    by
      obtain ⟨c,k,hb⟩ := G.bump j
      exact KineticRiesz.Impl.LaneF.bump_invariant (show BumpWith q hq c k (G.u j) from hb)
  have hmul : (fun z => G.a j * G.u j z / G.a j) = G.u j :=
    funext fun z => mul_div_cancel_left₀ _ (G.apos j).ne'
  refine ⟨hcd', hcs.comp_left (g := fun x : ℝ => G.a j * x) (mul_zero _),
    fun α z => by rw [hi], fun z => mul_nonneg (G.apos j).le (hp.1 z), G.dominates j, G.apos j, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (hp.2.1.const_mul (G.a j))
      (ae_of_all _ fun z => mul_nonneg (G.apos j).le (hp.1 z)), integral_const_mul, hp.2.2, mul_one]
  · rw [hmul]; exact G.bump j

end KineticRiesz.Impl.LaneF.ContinuumUltra
