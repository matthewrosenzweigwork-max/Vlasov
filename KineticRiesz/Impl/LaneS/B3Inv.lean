module

public import KineticRiesz.Impl.LaneD.PairI1M0
public import KineticRiesz.Impl.LaneD.PairInverse0

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): a measurable left inverse of the central phase on the compact set

Source l.6513-6522 ("chart inversion": the group data determine the pair parameters). On the compact parameter set
`Q = qParam 0 '' kSet d Kp Ku a b` (`s = 0`), `q ↦ pairCentral 0 lam N q` is continuous (D's `central_fwd_lip0`) and
injective (D's `central_inverse_lip0`), hence a closed embedding of the compact space `Q`; Mathlib's
`exists_measurable_extend` gives a measurable `ι` with `ι (pairCentral 0 lam N q) = q` on `Q`.

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Metric Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.PairI1M0

variable {d : ℕ}

theorem isCompact_qSet {Kp Ku : Set ℝ} (hKp : IsCompact Kp) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    IsCompact (qParam 0 '' kSet d Kp Ku a b) :=
  (isCompact_kSet hKp hKu a b).image_of_continuousOn (continuousOn_qParam0 ha)

theorem continuousOn_pairCentral {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (pairCentral (d := d) 0 lam N) (qParam 0 '' kSet d Kp Ku a b) := by
  obtain ⟨Lf, hLf⟩ := central_fwd_lip0 (d := d) (lam := lam) (N := N) hlam (by omega) hKp hKp0 hKu
    (b := b) ha
  refine continuousOn_of_qParam0 hKp hKp0 hKu ha (L := Lf) fun k hkK k' hkK' => ?_
  obtain ⟨w, hw, hcw⟩ := pairCentral_qParam0 hlam hN (domain0 hKp0 ha hkK)
  obtain ⟨w', hw', hcw'⟩ := pairCentral_qParam0 hlam hN (domain0 hKp0 ha hkK')
  rw [hcw, hcw']
  exact (KineticRiesz.Impl.LaneD.PairI1M.dist_config_le hw hw' 0).trans (hLf k hkK k' hkK' w w' hw hw')

theorem injOn_pairCentral {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    InjOn (pairCentral (d := d) 0 lam N) (qParam 0 '' kSet d Kp Ku a b) := by
  obtain ⟨L, hL⟩ := KineticRiesz.Impl.LaneD.PairInverse0.central_inverse_lip0 (d := d) (lam := lam)
    (N := N) hlam (by omega) hKp hKp0 hKu (b := b) ha
  rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ heq
  obtain ⟨w, hw, hcw⟩ := pairCentral_qParam0 hlam hN (domain0 hKp0 ha hk)
  obtain ⟨w', hw', hcw'⟩ := pairCentral_qParam0 hlam hN (domain0 hKp0 ha hk')
  have h0 : w 0 = w' 0 := by rw [← hcw, ← hcw']; exact heq
  have := hL k hk k' hk' w w' hw hw'
  rw [h0, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

/-- A measurable left inverse of the central phase on `Q`. -/
theorem exists_measurable_leftInv {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ∃ ι : Config d 2 → ℝ × Pos d × Pos d × ℝ, Measurable ι ∧
      ∀ q ∈ qParam 0 '' kSet d Kp Ku a b, ι (pairCentral 0 lam N q) = q := by
  set Q := qParam 0 '' kSet d Kp Ku a b with hQ
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_qSet hKp hKu ha)
  set f : Q → Config d 2 := fun q => pairCentral 0 lam N q.1 with hf
  have hfc : Continuous f :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_pairCentral hlam hN hKp hKp0 hKu ha)
  have hfi : Function.Injective f := fun q q' h =>
    Subtype.ext (injOn_pairCentral hlam hN hKp hKp0 hKu ha q.2 q'.2 h)
  have hemb : MeasurableEmbedding f := (hfc.isClosedEmbedding hfi).measurableEmbedding
  obtain ⟨ι, hιm, hι⟩ := hemb.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe
    (fun _ => ⟨0⟩)
  exact ⟨ι, hιm, fun q hq => congrFun hι ⟨q, hq⟩⟩

end KineticRiesz.Impl.LaneS.B3
