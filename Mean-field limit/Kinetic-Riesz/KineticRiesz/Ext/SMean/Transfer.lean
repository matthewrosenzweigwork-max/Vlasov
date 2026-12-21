module
public import KineticRiesz.Ext.SMean.Pad
public import KineticRiesz.Frozen.LaneE.ClampT
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T

theorem cost_transfer (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (k : ℕ) (G : (n : ℕ) → I → Config d (k+n) → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (G n))) (hp : ∀ n t Z, 0 ≤ G n t Z)
    {r : ℕ → ℝ≥0∞} (hr0 : Tendsto r atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, ∀ t : I, eLpNorm (G n t) 1 (prodLaw (f t) (k+n)) ≤ r n)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n => prodLaw f₀ (k+n) {Z | ε ≤ ∫⁻ u in Icc (0:ℝ) T,
      ENNReal.ofReal (G n (clampT T u) (particlePath (newtonField K) T Z (clampT T u)))})
      atTop (𝓝 0) := by
  obtain ⟨H,he,hm',hp'⟩ := extend_cost G hm hp
  have hP : ∀ N, IsProbabilityMeasure (prodLaw f₀ N) := prodLaw_isProbabilityMeasure' hf.1
  have hc : ContiguousTo (prodLaw f₀) (prodLaw f₀) := fun _ _ h => h
  let D (N : ℕ) (p : ℝ × Config d N) := H N (clampT T p.1) p.2
  have hD (N) : Measurable (D N) :=
    (hm' N).comp (((show Continuous (clampT T) from continuous_projIcc (h := T.2)).measurable.comp
      measurable_fst).prodMk measurable_snd)
  have ht : Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
      ENNReal.ofReal (D N (t,Z)) ∂prodLaw (f t) N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => r n * volume (Icc (0:ℝ) T)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hr0
        (Or.inr (by simp : volume (Icc (0:ℝ) T) ≠ ⊤))
    apply (padded_limit (k:=k)).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hG] with n hn
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [D,he,show clampT T u = ⟨u,hu⟩ from projIcc_of_mem T.2 hu]
    exact (cost_first ((hm n).comp measurable_prodMk_left) (hp n ⟨u,hu⟩)).trans_le (hn ⟨u,hu⟩)
  have h := integral_transfer hd hK2 hs hKb hr hw hf hT0 hT hc hsol D hD
    (fun N p => hp' N _ _) ht ε hε
  refine ((padded_limit (k:=k)).mp h).congr (fun n => ?_)
  congr 1
  ext Z
  suffices heq : (∫⁻ u in Icc (0:ℝ) T, if h : u ∈ Icc (0:ℝ) T then
      ENNReal.ofReal (D (k+n) (u,particlePath (newtonField K) T Z ⟨u,h⟩)) else 0) =
      ∫⁻ u in Icc (0:ℝ) T, ENNReal.ofReal (G n (clampT T u)
        (particlePath (newtonField K) T Z (clampT T u))) from by
    simp only [mem_ofPred_eq,heq]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simp only [dite_eq_left hu,D,he,show clampT T u = ⟨u,hu⟩ from projIcc_of_mem T.2 hu]
theorem cost_transfer_point (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (k : ℕ) (G : (n : ℕ) → I → Config d (k+n) → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (G n))) (hp : ∀ n t Z, 0 ≤ G n t Z)
    {r : ℕ → ℝ≥0∞} (hr0 : Tendsto r atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, ∀ t : I, eLpNorm (G n t) 1 (prodLaw (f t) (k+n)) ≤ r n)
    (t : I) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n => prodLaw f₀ (k+n) {Z | ε ≤ ENNReal.ofReal
      (G n t (particlePath (newtonField K) T Z t))}) atTop (𝓝 0) := by
  obtain ⟨H,he,hm',hp'⟩ := extend_cost G hm hp
  have hP : ∀ N, IsProbabilityMeasure (prodLaw f₀ N) := prodLaw_isProbabilityMeasure' hf.1
  have hc : ContiguousTo (prodLaw f₀) (prodLaw f₀) := fun _ _ h => h
  have ht : ENNReal.ofReal T < vlasovTStar K w f₀ := by simpa using hT
  obtain ⟨u,Ψ,hu,huniq,hmain⟩ :=
    KineticRiesz.thm_main hd K s hs hK2 CK hKb hr w f₀ hw hf T hT0 ht _ hP hc
  obtain ⟨hpath,hcont⟩ := (hmain (fun N => ((N:ℝ)-1)⁻¹) (Or.inl rfl)).2.2.1
  let P (N) := lawAt (newtonField K) T (prodLaw f₀ N) t
  have hco : ContiguousTo P (prodLaw (f t)) := by
    rw [(huniq f Φ hsol t t.2).1]
    exact hcont (fun _ => t)
  let A (N : ℕ) := {Z | ε ≤ ENNReal.ofReal (H N t Z)}
  have hA (N) : MeasurableSet (A N) :=
    measurableSet_le measurable_const ((hm' N).comp measurable_prodMk_left).ennreal_ofReal
  have hzero : Tendsto (fun N => prodLaw (f t) N (A N)) atTop (𝓝 0) := by
    let e := min ε 1
    have h0 : 0 < e := lt_min hε one_pos
    have hne : e ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hlim : Tendsto (fun n => r n / e) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.div_const hr0 (Or.inr h0.ne')
    apply (padded_limit (k:=k)).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hG] with n hn
    have hmt : Measurable (G n t) := (hm n).comp measurable_prodMk_left
    refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div
      hmt.ennreal_ofReal.aemeasurable h0.ne' hne).trans
      (ENNReal.div_le_div_right ((cost_first hmt (hp n t)).trans_le (hn t)) _))
    simp only [A,he]
    intro Z hZ
    exact le_trans (min_le_left ε 1) (show ε ≤ ENNReal.ofReal (G n t Z) from hZ)
  refine ((padded_limit (k:=k)).mp (hco A hA hzero)).congr (fun n => ?_)
  unfold P lawAt
  rw [Measure.map_apply_of_aemeasurable (show AEMeasurable (fun Z => particlePath (newtonField K) T Z t) (prodLaw f₀ (k+n)) from hpath _ t) (hA _)]
  simp only [A,he,preimage_ofPred_eq]
#print axioms cost_transfer
#print axioms cost_transfer_point
end KineticRiesz.Pro.Tagged
