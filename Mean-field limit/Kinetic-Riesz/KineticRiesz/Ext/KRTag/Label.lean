module
public import KineticRiesz.Ext.KRTag.Exchange
public import KineticRiesz.Ext.KRTag.PathError
public import KineticRiesz.Frozen.LaneC.ThmMain
/-! Fixed-label trajectories from the verified full-range line 233. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem tagged_position_limit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) {k : ℕ} (i : Fin k) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ∃ t : Icc (0:ℝ) T, ε ≤ dist (particlePath (newtonField K) T Z t (Fin.castAdd n i)).1
        (Zf t ⟨0,le_rfl,T.2⟩ (Z (Fin.castAdd n i))).1}) atTop (𝓝 0) := by
  let := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
  obtain ⟨g,Ψ,hsol',hu,hmain⟩ := KineticRiesz.thm_main hd K s hs hK2 CK hKb hr w f₀ hw hf T
    hT0 (by simpa using hT) (prodLaw f₀) (LaneE.prodLaw_isProbabilityMeasure hf.1)
    (LaneE.contiguousTo_refl _)
  have hm := (hmain (fun N => ((N:ℝ)-1)⁻¹) (.inl rfl)).2.1
  intro ε hε
  have hlabel := exchange_label (P := prodLaw f₀) (LaneE.prodLaw_isSymmetric hf.1)
    (phaseErr K Ψ T) (phaseErr_measurable hK2 hKb hs hsol') (phaseErr_perm K Ψ T)
    hm i (ENNReal.ofReal_pos.mpr hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlabel
    (fun _ => zero_le) (fun n => measure_mono ?_)
  rintro Z ⟨t,ht⟩
  rw [tag_flow_eq hd hK2 hs hKb hr hw hsol hZ,(hu f Φ hsol t t.2).2] at ht
  simp only [mem_setOf_eq,phaseErr]
  apply le_iSup_of_le t
  rw [edist_dist,Prod.dist_eq]
  exact ENNReal.ofReal_le_ofReal (ht.trans (le_max_left _ _))

#print axioms tagged_position_limit
end KineticRiesz.Pro.Tagged
