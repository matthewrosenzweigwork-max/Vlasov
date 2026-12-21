module

public import KineticRiesz.LaneG.FailureCentralGen

/-!
# th:failure, sub-chain (v): almost-sure transfer of deterministic consequences of the allowed event

`ae_centralLaw_of` (staged) needs a measurable target property and only a measurable weakening of
the allowed event. Consequences of `lem_perturb` (eq:motion at the endpoints, used by Fv1 and Fv5e,
source l.6380-6401) need `IsAllowedCenters` itself and involve `exactFlowAt`, whose measurability is
not available. Here, when the allowed event is measurable (`measurableSet_allowed_pos`,
`measurableSet_allowed_zero`) and the internal phases lie in a measurable set of mean-zero
configurations, the group centres and internal phases are read off the configuration itself
(`grpCen`, `grpInt`, continuous), so the almost-sure set is measurable and ANY property implied
deterministically holds almost surely.

UNCONDITIONAL. Consumers: Fv1 (both halves), Fv5e.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG

variable {d : ℕ}

/-- Mean phase of group `i`. -/
@[expose] def grpCen {m n : ℕ} (Z : Config d (m * n)) (i : Fin n) : Phase d :=
  (m : ℝ)⁻¹ • ∑ a : Fin m, Z (finProdFinEquiv (a, i))

/-- Internal phase of group `i` (relative to its mean). -/
@[expose] def grpInt {m n : ℕ} (Z : Config d (m * n)) (i : Fin n) : Config d m :=
  fun a => Z (finProdFinEquiv (a, i)) - grpCen Z i

theorem grpConfig_zero_apply {m n : ℕ} (C P : Fin n → Pos d) (X : Fin n → Config d m)
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X) (a : Fin m) (i : Fin n) :
    grpConfig C P (fun i => W (X i)) 0 (finProdFinEquiv (a, i)) = (C i, P i) + X i a := by
  simp [grpConfig, hW0, Prod.ext_iff]

/-- Every configuration is the time-`0` group configuration of its centres and internal phases. -/
theorem grpConfig_grpCen_grpInt {m n : ℕ} (Z : Config d (m * n))
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X) :
    grpConfig (fun i => (grpCen Z i).1) (fun i => (grpCen Z i).2) (fun i => W (grpInt Z i)) 0 = Z := by
  funext j
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [grpConfig_zero_apply _ _ _ W hW0]
  simp [grpInt]

theorem grpCen_grpConfig {m n : ℕ} (hm : 0 < m) (C P : Fin n → Pos d) (X : Fin n → Config d m)
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X) (i : Fin n)
    (hX : ∑ a, X i a = 0) :
    grpCen (grpConfig C P (fun i => W (X i)) 0) i = (C i, P i) := by
  unfold grpCen
  simp only [grpConfig_zero_apply _ _ _ W hW0, Finset.sum_add_distrib, hX, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem grpInt_grpConfig {m n : ℕ} (hm : 0 < m) (C P : Fin n → Pos d) (X : Fin n → Config d m)
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X) (i : Fin n)
    (hX : ∑ a, X i a = 0) :
    grpInt (grpConfig C P (fun i => W (X i)) 0) i = X i := by
  funext a
  simp only [grpInt, grpCen_grpConfig hm C P X W hW0 i hX, grpConfig_zero_apply _ _ _ W hW0]
  abel

theorem continuous_grpCen {m n : ℕ} (i : Fin n) : Continuous fun Z : Config d (m * n) => grpCen Z i := by
  unfold grpCen
  fun_prop

theorem continuous_grpInt {m n : ℕ} (i : Fin n) : Continuous fun Z : Config d (m * n) => grpInt Z i := by
  unfold grpInt
  have := continuous_grpCen (d := d) (m := m) i
  fun_prop

/-- **A.s. transfer.** With a measurable allowed event and internal phases a.s. in a measurable set
of mean-zero configurations, every property implied deterministically by "allowed centres and
internal phases in `K`" holds almost surely under the central law; no measurability of the property. -/
theorem ae_centralLaw_of_meas {m n : ℕ} (hm : 0 < m) (cp : Measure (Pos d × Pos d))
    (θ : Measure (Config d m)) [SigmaFinite cp] [SigmaFinite θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hA : MeasurableSet {x : Fin n → Phase d | allowed (fun i => (x i).1) (fun i => (x i).2)})
    (K : Set (Config d m)) (hK : MeasurableSet K) (hK0 : ∀ X ∈ K, ∑ a, X a = 0)
    (hθ : ∀ᵐ X ∂θ, X ∈ K) (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    (p : Config d (m * n) → Prop)
    (hdet : ∀ (C P : Fin n → Pos d) (X : Fin n → Config d m), allowed C P → (∀ i, X i ∈ K) →
      p (grpConfig C P (fun i => W (X i)) 0)) :
    ∀ᵐ Z ∂(centralLaw cp θ allowed W), p Z := by
  set T : Set (Config d (m * n)) :=
    {Z | allowed (fun i => (grpCen Z i).1) (fun i => (grpCen Z i).2) ∧ ∀ i, grpInt Z i ∈ K} with hT
  have hcen : Measurable fun Z : Config d (m * n) => fun i => grpCen Z i :=
    measurable_pi_iff.2 fun i => (continuous_grpCen i).measurable
  have hTm : MeasurableSet T :=
    Measurable.setOf (Measurable.and (hA.preimage hcen).mem
      (Measurable.forall fun i => (hK.preimage (continuous_grpInt i).measurable).mem))
  have hQm : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} :=
    hA.preimage (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i))
  have hae := ae_centralLaw_of cp θ allowed allowed hQm (fun _ _ h => h) K hθ W hW0 (· ∈ T) hTm
    (fun C P X hCP hX => by
      refine ⟨?_, fun i => ?_⟩
      · have e : (fun i => grpCen (grpConfig C P (fun i => W (X i)) 0) i) = fun i => (C i, P i) :=
          funext fun i => grpCen_grpConfig hm C P X W hW0 i (hK0 _ (hX i))
        simp only [e]
        exact hCP
      · rw [grpInt_grpConfig hm C P X W hW0 i (hK0 _ (hX i))]
        exact hX i)
  filter_upwards [hae] with Z hZ
  rw [← grpConfig_grpCen_grpInt Z W hW0]
  exact hdet _ _ _ hZ.1 hZ.2

end KineticRiesz.Impl.LaneG.Failure
