module

public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import KineticRiesz.Impl.LaneG.FailEntPerm
public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.densMeas

/-!
# th:failure (iii), node Fiii5 (part: I3-D from I3-Dk at `k = 1`)

B's note N1 (REVIEW_I3Dk.md): Fiii5 also delivers I3-D via the `k = 1` corollary of I3-Dk.

* `i3dk_one_imp_i3d` — copied verbatim (statement and proof) from B's review probe
  Workers/B/probes/i3dk/K1red_3.lean (gate rc=0, K1red_3.out; axioms std, K1red_3ax.out), provenance B;
  only the namespace differs.
* `i3d_of_i3dk` — the I3-D conclusion (FailureAssemblyCond_stmt 8eae8a17 form, `P := failLaw δ s`) for given
  `δ, s` from the I3-Dk conclusion (I3Dk.lean.txt c5525798 example 2 body) for the same `δ, s`.
  A CONDITIONAL helper (the I3-Dk conclusion is a hypothesis): it becomes the I3-D v2 provider once the
  I3-Dk v2 export is proved. Not counted on its own.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- B's `k = 1` reduction (provenance: Workers/B/probes/i3dk/K1red_3.lean, verbatim). -/
theorem i3dk_one_imp_i3d {d m n : ℕ} (fc : Phase d → ℝ) (Q : Measure (Config d (m * n)))
    (c : ℝ≥0∞) (hk : 1 ≤ m * n)
    (h : c • ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
                Function.Injective fun i : Fin 1 => grpIdx (m := m) (σ (Fin.castLE hk i))).card :
                ℝ≥0∞)⁻¹) •
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m * n)) =>
                Function.Injective fun i : Fin 1 => grpIdx (m := m) (σ (Fin.castLE hk i))),
              Q.map fun Z (i : Fin 1) => Z (σ (Fin.castLE hk i))) ≤ prodLaw fc 1) :
    (c • symmLaw Q).map (fun Z => Z ⟨0, hk⟩) ≤ densMeas fc := by
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
      Function.Injective fun i : Fin 1 => grpIdx (m := m) (σ (Fin.castLE hk i))) = Finset.univ :=
    Finset.filter_true_of_mem fun σ _ a b _ => Subsingleton.elim a b
  rw [hfilt, ← margLE_symmLaw] at h
  have he : Measurable (fun Y : Config d 1 => Y 0) := measurable_pi_apply 0
  have hm := Measure.map_mono (f := fun Y : Config d 1 => Y 0) h he
  have hR : (prodLaw fc 1).map (fun Y : Config d 1 => Y 0) = densMeas fc :=
    (measurePreserving_funUnique (densMeas fc) (Fin 1)).map_eq
  rw [hR] at hm
  refine le_of_eq_of_le ?_ hm
  have hproj : Measurable (fun Z : Config d (m * n) => fun i : Fin 1 => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [Measure.map_smul, Measure.map_smul, margLE, Measure.map_map he hproj]
  · rfl
  · exact he.aemeasurable
  · exact (measurable_pi_apply _).aemeasurable

/-- I3-D from I3-Dk (CONDITIONAL helper): the I3-Dk conclusion for `δ, s` gives the I3-D conclusion. -/
theorem i3d_of_i3dk {d : ℕ} (δ : FailData d) (s : ℝ)
    (hDk : ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k) :
    ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ h1 : 1 ≤ grpSize d * n,
        (ENNReal.ofReal (1 - ε) • failLaw δ s j lam n).map (fun Z => Z ⟨0, h1⟩) ≤
          densMeas (failF δ s) := by
  intro lam hlam ε hε
  filter_upwards [hDk lam hlam 1 le_rfl ε hε] with j hj
  filter_upwards [hj] with n hn h1
  rw [failLaw_eq_symmLaw_failMix]
  exact i3dk_one_imp_i3d (failF δ s) (failMix δ s j lam n) (ENNReal.ofReal (1 - ε)) h1 (hn h1)

end KineticRiesz.Impl.LaneC.FailIII
