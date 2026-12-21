module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICVelocity
public import KineticRiesz.Impl.LaneD.X7gExp
public import KineticRiesz.Impl.LaneI.X7gIC9c
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneI.X7gGP6

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneI.X7gIC5

@[expose] noncomputable def ClosingExp (d : ℕ) : ℝ :=
  max (((d : ℝ) - 3) / ((d : ℝ) - 1))
    ((d : ℝ) - ((d : ℝ) + 2 + 323 / 81) * (((d : ℝ) - 3) / ((d : ℝ) - 1)))

@[expose] noncomputable def SlabNorm {d : ℕ} (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)

@[expose] noncomputable def InitialEnergy {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ :=
  (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
    rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)

/-- The approved IC.9 statement, names for its slab sum and exponent only. -/
@[expose] def ICClosing : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ {s : ℝ}, 0 < s → s ≤ 2 → ∀ (S E Tbar : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ}, IsProbDensity f₀ → HasCompactSupport f₀ →
      SlabNorm f₀ ≤ ENNReal.ofReal S → InitialEnergy s f₀ ≤ E →
      ∀ {b : ℝ}, 0 < b → b ≤ Tbar → ∀ {f : ℝ → Phase d → ℝ}, IsSmoothRieszSol s 1 f₀ 0 b f →
      ∀ {Φ : ℝ → Phase d → Phase d}, IsSmoothCharFlow s 1 f 0 b Φ →
      ∀ {Λ : ℝ}, (∀ z, 1 + accel s f Φ b z ≤ Λ) → ∀ z : Phase d,
        1 + accel s f Φ b z ≤ C * (1 + Real.log (2 + Λ)) * Λ ^ ClosingExp d

@[expose] def UniformVelocity (d : ℕ) (s S E T : ℝ) : Prop :=
  ∃ P : ℝ, ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → HasCompactSupport f₀ →
      SlabNorm f₀ ≤ ENNReal.ofReal S → InitialEnergy s f₀ ≤ E →
    ∀ (b : ℝ), 0 < b → b ≤ T → ∀ (f : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ (Φ : ℝ → Phase d → Phase d),
      IsSmoothCharFlow s 1 f 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P

/-- IC.10u from the earlier IC.9 inequality, by absorbing at the actual supremum. -/
theorem ic10u_of_closing (hclose : ICClosing) :
    ∀ (d : ℕ) (s : ℝ), 4 ≤ d → 0 < s → s ≤ 2 → ∀ S E T, UniformVelocity d s S E T := by
  intro d s hd hs0 hs2 S E T
  obtain ⟨C, hC⟩ := hclose hd hs0 hs2 S E T
  obtain ⟨-, he₁, he₂⟩ := KineticRiesz.Impl.LaneD.X7g.inversecube_closing_exponents hd
  have he : ClosingExp d < 1 := max_lt he₁ he₂
  obtain ⟨P,hP⟩ := KineticRiesz.Impl.LaneI.X7gIC9c.absorb_log_pow (C := C) he
  refine ⟨P, ?_⟩
  intro f₀ hp hsm hc hS hE b hb hbT f hf Φ hΦ t ht z
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : s + 1 < (d : ℝ) := by linarith
  have hrange : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0,by linarith⟩
  let a := fun z : Phase d => 1 + accel s f Φ b z
  let Λ := sSup (Set.range a)
  obtain ⟨M,hM⟩ := KineticRiesz.Impl.LaneI.X7gIC9b.accel_bdd hrange hb.le hf Φ
  have hbdd : BddAbove (Set.range a) := ⟨M, fun _ ⟨w,hw⟩ => hw ▸ hM w⟩
  have hΛ : ∀ z : Phase d, a z ≤ Λ := fun z => le_csSup hbdd ⟨z,rfl⟩
  have hΛ1 : 1 ≤ Λ := (le_add_of_nonneg_right
    (KineticRiesz.Impl.LaneI.X7gIC9b.accel_nonneg hb.le f Φ 0)).trans (hΛ 0)
  have hQ : Λ ≤ C * (1 + Real.log (2 + Λ)) * Λ ^ ClosingExp d := by
    apply csSup_le (Set.range_nonempty a)
    rintro _ ⟨w,rfl⟩
    exact hC hp hc hS hE hb hbT hf hΦ hΛ w
  calc
    ‖(Φ t z).2 - z.2‖ ≤ accel s f Φ b z := velocity_le_accel hs0 hsd hb hf hΦ ht z
    _ ≤ a z := by unfold a; linarith
    _ ≤ Λ := hΛ z
    _ ≤ P := hP Λ hΛ1 hQ

theorem ic10_of_ic10u
    (hu : ∀ (d : ℕ) (s : ℝ), 4 ≤ d → 0 < s → s ≤ 2 → ∀ S E T, UniformVelocity d s S E T) :
    ∀ (d : ℕ) (s : ℝ), 4 ≤ d → 0 < s → s ≤ 2 →
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      HasCompactSupport f₀ →
    ∀ (T : ℝ), ∃ (P : ℝ), ∀ (b : ℝ), 0 < b → b ≤ T → ∀ (f : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ (Φ : ℝ → Phase d → Phase d),
      IsSmoothCharFlow s 1 f 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P := by
  intro d s hd hs0 hs2 f₀ hp hsm hc T
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hsm.continuous
  have hM' : ∀ z, f₀ z ≤ M := fun z => (le_abs_self _).trans (hM z)
  have hS : SlabNorm f₀ ≠ ⊤ :=
    (KineticRiesz.Impl.LaneI.X7gGP6.slab_sum_lt_top hc hM').ne
  obtain ⟨P,hP⟩ := hu d s hd hs0 hs2 (SlabNorm f₀).toReal (InitialEnergy s f₀) T
  refine ⟨P, hP f₀ hp hsm hc ?_ le_rfl⟩
  rw [ENNReal.ofReal_toReal hS]

end KineticRiesz.Impl.LaneF.ContinuumUltra
