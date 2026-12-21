module

public import KineticRiesz.Impl.LaneD.PairLaw
public import KineticRiesz.LaneG.FailureDataAdm

/-!
# th:failure (i), I1-M, branch `0 < s`: a.e. measurability of the central pair phase

Author: worker-D. Reviewer: worker-B. Interface: Workers/G/shared/I1M.lean.txt (4ee5efad, accepted by B).
This file proves the `0 < s` branch only (`i1m_pos`); the export with the exact I1-M text also
needs the `s = 0` branch and is NOT stated here.

Route (B's suggestion): on the compact parameter set, `k ↦ q` is a closed embedding (PairMeas) and
`k ↦ pairCentral (qParam k) = w 0` is Lipschitz (PairForward, member `1 = -` member `0`), so
`pairCentral` is continuous on `Q'`; the law is carried by `Q'` (PairLaw, F3).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairI1M

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairForward KineticRiesz.Impl.LaneD.PairMeas

variable {d : ℕ} {s lam : ℝ}

/-- Generic transfer: if `F ∘ qParam` is Lipschitz on the compact parameter set, then `F` is
continuous on `Q' = qParam '' kSet`. -/
theorem continuousOn_of_qParam {Z : Type*} [PseudoMetricSpace Z] (hs : 0 < s) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {F : ℝ × Pos d × Pos d × ℝ → Z} {L : ℝ}
    (hF : ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b,
      dist (F (qParam s k)) (F (qParam s k')) ≤ L * dist k k') :
    ContinuousOn F (qParam s '' kSet d Kp Ku a b) := by
  set K := kSet d Kp Ku a b
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_kSet hKp hKu a b)
  set e : K → ℝ × Pos d × Pos d × ℝ := fun k => qParam s k.1
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_qParam (Kp := Kp) (Ku := Ku) hs ha hb))
  have hinj : Function.Injective e := fun k k' h => by
    have hk := domain_of_mem_kSet hs hKp0 ha hb k.2
    have hk' := domain_of_mem_kSet hs hKp0 ha hb k'.2
    simp only [e, qParam, Prod.mk.injEq] at h
    exact Subtype.ext (PairUnique.pairParam_eq hs.le hk hk' h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hemb := (he.isClosedEmbedding hinj).isInducing
  have himg : e '' univ = qParam s '' K := by ext q; simp [e]
  rw [← himg, hemb.continuousOn_image_iff, continuousOn_univ]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun k k' => ?_).continuous
  exact (hF k.1 k.2 k'.1 k'.2).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)

/-- The level-`N` central configuration at `q = qParam k` is the time-`0` configuration of the
orbit of `k`. -/
theorem pairCentral_qParam (hs : 0 < s) (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {k : PairParam d}
    (hk : IsPairParamDomain s k) :
    ∃ w, IsPairOrbit s lam N k w ∧ pairCentral s lam N (qParam s k) = w 0 := by
  obtain ⟨w, hw⟩ := exists_isPairOrbit (N := N) hs.le hlam (by omega) k hk
  have hex : ∃ z : Config d 2, ∃ k' : PairParam d, IsPairParamDomain s k' ∧
      k'.1 = (qParam s k).1 ∧ pairNMinus s k' = (qParam s k).2.1 ∧
      pairNPlus s k' = (qParam s k).2.2.1 ∧ k'.2.2.2.2 = (qParam s k).2.2.2 ∧
      ∃ w, IsPairOrbit s lam N k' w ∧ w 0 = z :=
    ⟨w 0, k, hk, rfl, rfl, rfl, rfl, w, hw, rfl⟩
  obtain ⟨k', hk', h1, hm, hp, hu, w', hw', hz⟩ := Classical.choose_spec hex
  have hkk : k' = k := PairUnique.pairParam_eq hs.le hk' hk h1 hm hp hu
  subst hkk
  refine ⟨w', hw', ?_⟩
  have heq : pairCentral s lam N (qParam s k') = Classical.choose hex := by
    unfold pairCentral
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq, ← hz]

/-- For a pair orbit, the configuration distance is the member-`0` phase distance. -/
theorem dist_config_le {N : ℕ} {k k' : PairParam d} {w w' : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (hw' : IsPairOrbit s lam N k' w') (t : ℝ) :
    dist (w t) (w' t) ≤ dist (w t 0) (w' t 0) := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  fin_cases i
  · exact le_rfl
  · have h1 : w t 1 = -(w t 0) := by
      obtain ⟨a, b⟩ := pair_antisymm hw t
      exact Prod.ext a b
    have h1' : w' t 1 = -(w' t 0) := by
      obtain ⟨a, b⟩ := pair_antisymm hw' t
      exact Prod.ext a b
    simp only [Fin.mk_one, Fin.isValue]
    rw [h1, h1', dist_neg_neg]

/-- **I1-M, branch `0 < s`.** -/
theorem i1m_pos (δ : FailData d) (hd : 2 ≤ d) (hs : 0 < s) (hδ : IsFailData d s δ)
    (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hb, hab⟩ := PairCompact.exists_Icc_pos hs hε₂
  have hae := PairLaw.ae_mem_Q (d := d) hs hπs.continuous.measurable hϑs.continuous.measurable
    hπI hπK hϑK hgs.continuous.measurable hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hπI hKu
  obtain ⟨Lf, hLf⟩ := central_fwd_lip (d := d) (lam := lam) (N := N) hs hlam (by omega)
    (pmax := pmax) (U := U) hpmin ha hb
  have hcont : ContinuousOn (pairCentral s lam N)
      (qParam s '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) := by
    refine continuousOn_of_qParam hs hKp hπI hKu ha hb (L := Lf) fun k hkK k' hkK' => ?_
    have hk := domain_of_mem_kSet hs hπI ha hb hkK
    have hk' := domain_of_mem_kSet hs hπI ha hb hkK'
    obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
    obtain ⟨hp', he', -, -, hu', -⟩ := mem_kSet.1 hkK'
    obtain ⟨w, hw, hcw⟩ := pairCentral_qParam hs hlam hN hk
    obtain ⟨w', hw', hcw'⟩ := pairCentral_qParam hs hlam hN hk'
    rw [hcw, hcw']
    exact (dist_config_le hw hw' 0).trans
      (hLf k k' w w' hk hk' hw hw' (hKpI hp) he (hKuU _ hu) (hKpI hp') he' (hKuU _ hu'))
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hcont.aemeasurable (isCompact_Q hs hKp hKu ha hb).isClosed.measurableSet

end KineticRiesz.Impl.LaneD.PairI1M
