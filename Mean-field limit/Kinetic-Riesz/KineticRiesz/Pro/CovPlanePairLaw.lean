module

public import KineticRiesz.Impl.LaneD.PairI1Pos

/-! Refactor the inherited positive pair-density proof along its actual symmetry input.
No collision, inverse-map, or density statement is assumed; the new choice of S only
affects the second cap pushforward. -/
set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane

open MeasureTheory Measure Set Metric Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairDensity
open KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairMeas
open KineticRiesz.Impl.LaneD.PairLaw KineticRiesz.Impl.LaneD.PairI1Pos
open scoped ENNReal NNReal Pointwise

variable {d : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

/-- The law of speed, incoming direction, exchanged direction and scattering clock. -/
@[expose] def pairParamLawIso (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) :
    Measure (ℝ × Pos d × Pos d × ℝ) :=
  ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
    (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).prod
      ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).map S).prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))

theorem iso_nrm (x : Pos d) : S (nrm x) = nrm (S x) := by
  simp [nrm]

theorem preimage_iso_pball : S ⁻¹' pball d = pball d := by
  ext x
  simp [pball]

/-- The projected ball measure is invariant under the source isometry `S`. -/
theorem map_pball_iso :
    (((volume : Measure (Pos d)).restrict (pball d)).map nrm).map S =
      ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  have hS : Measurable S := S.continuous.measurable
  have hA : ((volume : Measure (Pos d)).restrict (pball d)).map S =
      (volume : Measure (Pos d)).restrict (pball d) := by
    have := (S.measurePreserving.restrict_preimage (measurableSet_pball (d := d))).map_eq
    rwa [preimage_iso_pball S] at this
  rw [Measure.map_map hS measurable_nrm]
  have hc : (S : Pos d → Pos d) ∘ nrm = nrm ∘ S := funext (iso_nrm S)
  rw [hc, ← Measure.map_map measurable_nrm hS, hA]

theorem capLaw_iso_le {g : Pos d → ℝ} {M : ℝ} (hgM : ∀ x, g x ≤ M) :
    ((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).map S ≤
      (ENNReal.ofReal M * Module.finrank ℝ (Pos d)) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm := by
  calc _ ≤ ((ENNReal.ofReal M * Module.finrank ℝ (Pos d)) •
        ((volume : Measure (Pos d)).restrict (pball d)).map nrm).map S :=
        Measure.map_mono (capLaw_le hgM) S.continuous.measurable
    _ = _ := by
      rw [Measure.map_smul _ S.continuous.measurable.aemeasurable, map_pball_iso S]

theorem pairParamLawIso_le {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {M Mg : ℝ} (hπ : ∀ x, π x ≤ M)
    (hϑ : ∀ x, ϑ x ≤ M) (hg : ∀ x, g x ≤ Mg) :
    pairParamLawIso S π ϑ g ≤
      (ENNReal.ofReal M * ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) *
        ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) * ENNReal.ofReal M))) •
        ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX := by
  have hW : ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX =
      ((volume : Measure ℝ).map id).prod
        ((((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
          ((((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
            ((volume : Measure ℝ).map id))) := by
    rw [Measure.map_prod_map _ _ measurable_nrm measurable_id,
      Measure.map_prod_map _ _ measurable_nrm (measurable_nrm.prodMap measurable_id),
      Measure.map_prod_map _ _ measurable_id
        (measurable_nrm.prodMap (measurable_nrm.prodMap measurable_id))]
    have hv : (volume : Measure ℝ) = (volume : Measure ℝ).restrict univ := Measure.restrict_univ.symm
    rw [hv, Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    rfl
  rw [hW, Measure.map_id]
  unfold pairParamLawIso
  have : SFinite (((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val).map S |>.prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))) := inferInstance
  have : SFinite ((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val |>.prod
      (((((volume : Measure (Pos d)).toSphere).withDensity fun n =>
      ENNReal.ofReal (g n)).map Subtype.val).map S |>.prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x)))) := inferInstance
  calc _ ≤ (ENNReal.ofReal M • (volume : Measure ℝ)).prod
        (((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) •
            ((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
          (((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) •
              ((volume : Measure (Pos d)).restrict (pball d)).map nrm).prod
            (ENNReal.ofReal M • (volume : Measure ℝ)))) :=
        prod_le_prod' (withDensity_le_const hπ)
          (prod_le_prod' (capLaw_le hg) (prod_le_prod' (capLaw_iso_le S hg) (withDensity_le_const hϑ)))
    _ = _ := by
      simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      congr 1
      ring

theorem ae_capLawm_iso {g : Pos d → ℝ} (hg : Measurable g) :
    ∀ᵐ n ∂(((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).map S),
      ‖S.symm n‖ = 1 ∧ g (S.symm n) ≠ 0 := by
  have hm : MeasurableSet {n : Pos d | ‖S.symm n‖ = 1 ∧ g (S.symm n) ≠ 0} :=
    measurableSet_capm hg |>.preimage S.symm.continuous.measurable
  rw [ae_map_iff S.continuous.measurable.aemeasurable hm]
  filter_upwards [ae_capLawm hg] with n hn
  simpa using hn

theorem ae_mem_Q_iso {s : ℝ} (hs : 0 < s) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ} {Kp Ku : Set ℝ}
    (hπ : Measurable π) (hϑ : Measurable ϑ) (hKp0 : Kp ⊆ Ioi 0)
    (hπK : ∀ x, π x ≠ 0 → x ∈ Kp) (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku) (hg : Measurable g)
    (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (S b)| ≤ 2 * ε)
    {a b : ℝ} (hab : ∀ e, 0 < e → e < 1 → |Real.cos (2 * pairTheta s e)| ≤ 2 * ε → e ∈ Icc a b) :
    ∀ᵐ q ∂(pairParamLawIso S π ϑ g), q ∈ qParam s '' kSet d Kp Ku a b := by
  have h1 : ∀ᵐ q ∂(pairParamLawIso S π ϑ g), q.1 ∈ Kp := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_ne hπ hπK)
  have h2 : ∀ᵐ q ∂(pairParamLawIso S π ϑ g), ‖q.2.1‖ = 1 ∧ g q.2.1 ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm hg))
  have h3 : ∀ᵐ q ∂(pairParamLawIso S π ϑ g),
      ‖S.symm q.2.2.1‖ = 1 ∧ g (S.symm q.2.2.1) ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm_iso S hg)))
  have h4 : ∀ᵐ q ∂(pairParamLawIso S π ϑ g), q.2.2.2 ∈ Ku := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_ne hϑ hϑK)))
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  obtain ⟨hm, hgm⟩ := hq2
  obtain ⟨hn', hgn'⟩ := hq3
  have hSSR : S (S.symm q.2.2.1) = q.2.2.1 := S.apply_symm_apply _
  have hpl : ‖q.2.2.1‖ = 1 := by rw [← hSSR, LinearIsometryEquiv.norm_map, hn']
  have hcq : |inner ℝ q.2.1 q.2.2.1| ≤ 2 * ε := by
    have := hcap q.2.1 (S.symm q.2.2.1) hm hn' hgm hgn'
    rwa [hSSR] at this
  obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := KineticRiesz.Impl.LaneD.PairCentralSpec.exists_pairParam (u₀ := q.2.2.2) hs.le
    (hKp0 hq1) hm hpl (hcq.trans_lt hε)
  have hcos : |Real.cos (2 * pairTheta s k.2.1)| ≤ 2 * ε := by
    have := KineticRiesz.Impl.LaneD.PairCompact.inner_pairNMinus_pairNPlus s k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2
    rw [hk2, hk3] at this
    rw [← abs_neg, ← this]
    exact hcq
  have he := hab k.2.1 (hk.2.1 hs).1 (hk.2.1 hs).2 hcos
  refine ⟨k, mem_kSet.2 ⟨hk1 ▸ hq1, he, hk.2.2.2.1, hk.2.2.2.2.1, hk4 ▸ hq4, hk.2.2.2.2.2⟩, ?_⟩
  simp only [qParam, hk1, hk2, hk3, hk4]

theorem map_centralOneIso_eq {s : ℝ} (hs : 0 < s) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ}
    {Kp Ku : Set ℝ} (hπ : Measurable π) (hϑ : Measurable ϑ) (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) (hπK : ∀ x, π x ≠ 0 → x ∈ Kp)
    (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku) (hM : ∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) (hg : Measurable g)
    (hgM : ∃ M, ∀ x, g x ≤ M) (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (S b)| ≤ 2 * ε) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      (pairParamLawIso S π ϑ g).map (KineticRiesz.Impl.LaneD.PairScale.centralOne d s lam) =
        (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
  obtain ⟨M, hMb⟩ := hM
  obtain ⟨Mg, hMg⟩ := hgM
  obtain ⟨a, b, ha, hb, hab⟩ := KineticRiesz.Impl.LaneD.PairCompact.exists_Icc_pos hs hε
  have hQ := isCompact_Q (d := d) hs hKp hKu ha hb
  have hcont := continuousOn_centralOne (d := d) (lam := lam) hs hlam hKp hKp0 hKu ha hb
  obtain ⟨L, hL⟩ := central_inverse_lip_Q (d := d) (lam := lam) hs hlam hKp hKp0 hKu ha hb
  have hae := ae_mem_Q_iso S hs hπ hϑ hKp0 hπK hϑK hg hε hcap hab
  have hle := pairParamLawIso_le S (π := π) (ϑ := ϑ) (g := g) (fun x => (hMb x).1) (fun x => (hMb x).2)
    hMg
  have hCt : ENNReal.ofReal M * ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) *
      ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) * ENNReal.ofReal M)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
        ENNReal.ofReal_ne_top))
  obtain ⟨C, hC, hmap⟩ := map_le_of_lip_inverse hQ hcont hL hae hCt hle
  have hK := hQ.image_of_continuousOn hcont
  have hνK : (pairParamLawIso S π ϑ g).map (KineticRiesz.Impl.LaneD.PairScale.centralOne d s lam)
      (KineticRiesz.Impl.LaneD.PairScale.centralOne d s lam '' (qParam s '' kSet d Kp Ku a b))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_centralOne hs hlam hKp hKp0 hKu ha hb hae) hK.isClosed.measurableSet.compl]
    exact measure_mono_null (fun q hq hqQ => hq (mem_image_of_mem _ hqQ)) (ae_iff.1 hae)
  exact exists_density hK hνK hC hmap

end KineticRiesz.Pro.CovPlane
