module
public import KineticRiesz.Ext.KRReview.Caps
public import KineticRiesz.Ext.KRLaw.Core
public import KineticRiesz.Ext.KRTraj.Free
public import KineticRiesz.Impl.LaneD.PairCompact
public import KineticRiesz.Impl.LaneD.PairI1M
public import KineticRiesz.LaneG.Sec5Symmetry

/-! Pointwise strengthening of PairCompact.pairCentral_compact on the exhausted
cores. Use PairCentralSpec.exists_pairParam and PairI1M.pairCentral_qParam
there, so comparisons may involve two arbitrary points of the core. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.PairCompact
  KineticRiesz.Impl.LaneD.PairCentralSpec KineticRiesz.Impl.LaneD.PairInverse
  KineticRiesz.Impl.LaneC.FailIII

variable {s lam a b c η : ℝ} {δ : FailData d}


theorem compact_cut (hd : 2 ≤ d) (hs : 0 < s) (hδ : IsFailData d s δ) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      ∀ j q, q ∈ pairCut δ j → ∃ k ∈ K, qParam s k = q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨-, -, -, hπc, hπI, -, -, -, hϑc, ε₀, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, -, -, hgU, -, -, hcap⟩ := hcapd
  obtain ⟨l, r, hlr, hgood⟩ := exists_Icc_dom hs.le hε₂
  refine ⟨(tsupport δ.π ×ˢ Icc l r ×ˢ Metric.sphere (0 : Pos d) 1 ×ˢ Metric.sphere (0 : Pos d) 1 ×ˢ
      tsupport δ.ϑ) ∩ {k | inner ℝ k.2.2.1 k.2.2.2.1 = (0 : ℝ)}, ?_, ?_, ?_⟩
  · refine (hπc.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
      ((isCompact_sphere _ _).prod hϑc)))).inter_right ?_
    exact isClosed_eq ((continuous_fst.comp (continuous_snd.comp continuous_snd)).inner
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      continuous_const
  · rintro k ⟨⟨h1, h2, h3, h4, -⟩, h5⟩
    rw [mem_sphere_zero_iff_norm] at h3 h4
    exact ⟨hπI h1, (hlr _ h2).1, (hlr _ h2).2, h3, h4, h5⟩
  · rintro j q ⟨hp,hπ,hm,hgm,hn,hgn,hϑ⟩
    have ht : 0 < 1/((j:ℝ)+2) := by positivity
    have hn' := hn
    rw [LinearIsometryEquiv.norm_map] at hn'
    have hin : |inner ℝ q.2.1 q.2.2.1| ≤ 2 * ε₀ := by
      have := hcap q.2.1 (srcS d q.2.2.1) hm hn (hgU _ (ht.trans_le hgm).ne')
        (hgU _ (ht.trans_le hgn).ne')
      rwa [isSec5Symmetry_srcS d _] at this
    obtain ⟨k,hk,hk1,hk2,hk3,hk4⟩ := exists_pairParam (u₀:=q.2.2.2) hs.le hp hm hn'
      (hin.trans_lt hε₂)
    have hcos : |Real.cos (2 * pairTheta s k.2.1)| ≤ 2 * ε₀ := by
      rw [← hk2, ← hk3, inner_pairNMinus_pairNPlus s k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2,
        abs_neg] at hin
      exact hin
    refine ⟨k, ⟨⟨?_, hgood _ hk.2.1 hk.2.2.1 hcos, ?_, ?_, ?_⟩, hk.2.2.2.2.2⟩, ?_⟩
    · rw [hk1]; exact subset_tsupport _ (ht.trans_le hπ).ne'
    · rw [mem_sphere_zero_iff_norm]; exact hk.2.2.2.1
    · rw [mem_sphere_zero_iff_norm]; exact hk.2.2.2.2.1
    · rw [hk4]; exact subset_tsupport _ (ht.trans_le hϑ).ne'
    · exact Prod.ext hk1 (Prod.ext hk2 (Prod.ext hk3 hk4))

#print axioms compact_cut
end KineticRiesz.Pro.Round
