module

public import KineticRiesz.Ext.ICProof.Serre
public import KineticRiesz.Ext.ICLocal.IC4
public import KineticRiesz.Ext.ICLocal.IC5

/-!
# Isolated consumer applications of the proved IC.1 estimate

Explicit type ascriptions are used throughout. The IC.4 statement is the whole
version 1 target. The IC.5 ascription is the determinant step with the actual
endpoint and interior costs, before bounding those costs on velocity cubes.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3
open KineticRiesz.Impl.LaneI.X7gIC5 KineticRiesz.Pro.IC.Applications
open scoped ENNReal

namespace KineticRiesz.Pro.IC.Checked

theorem serre_checked :
  ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : ℝ × Pos d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (M : ℝ),
      (∀ i j, Integrable (fun p => A p i j)) →
      HasCompactSupport A →
      (∀ p, (A p).PosSemidef) →
      (∀ (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (K : ℝ),
          (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => Ψ p i)) →
          (∀ i, HasCompactSupport (fun p => Ψ p i)) →
          (∀ p i, |Ψ p i| ≤ K) →
          |rowDivPair A Ψ| ≤ M * K) →
      ∫⁻ p, ENNReal.ofReal ((A p).det ^ ((1 : ℝ) / d)) ≤
        ENNReal.ofReal (C * M ^ (1 + (1 : ℝ) / d)) :=
  KineticRiesz.Pro.IC.serre

theorem serre_spacetime_bound : (∀ {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) (B E : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
      (hB : ∀ z, f₀ z ≤ B)
      (hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
      {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f),
      ∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f p.1) p.2 ^ (((d : ℝ) + 3) / d)) ≤ ENNReal.ofReal C) :=
  Applications.serre_spacetime_bound KineticRiesz.Pro.IC.serre

theorem label_determinant_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
      (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
      {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
      {Yi : ℝ → Phase d → Phase d}
      (hYi : ∀ t ∈ Set.Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
      {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d)
      {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b) {a : ℝ} (ha : 0 < a),
      ENNReal.ofReal (a ^ (1 / (d : ℝ))) *
        (∫⁻ p, ENNReal.ofReal ((labelField H f₀ Yi ν T p).det ^ (1 / (d : ℝ)))) ≤
          ENNReal.ofReal (C * (labelCost a s f (labelDensity H f₀ Yi ν) ν T) ^ (1 + 1 / (d : ℝ))) :=
  Applications.label_determinant_bound KineticRiesz.Pro.IC.serre hd

#check serre_checked
#check serre_spacetime_bound
#check label_determinant_bound
#print axioms serre_checked
#print axioms serre_spacetime_bound
#print axioms label_determinant_bound

end KineticRiesz.Pro.IC.Checked
