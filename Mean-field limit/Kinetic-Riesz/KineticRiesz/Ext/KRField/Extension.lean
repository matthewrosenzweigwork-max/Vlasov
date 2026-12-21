module

public import KineticRiesz.Ext.KRField.Transfer
public import KineticRiesz.Ext.KRField.Initial
public import KineticRiesz.Ext.KRField.Joint

/-! Passing the initial L² approximation through weak limits and contiguity. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem extension_of_linearization {d : ℕ} {f₀ : Phase d → ℝ}
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hf : IsProbDensity f₀) (hc : ContiguousTo Q (fun N => prodLaw f₀ N))
    {X Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {ζN : (N : ℕ) → Config d N → X} {ζ : Ω → X}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (hpath : TendstoInDistribution ζN l ζ Q P)
    {F : ℕ → X → ℝ} {H : X → ℝ} (hF : ∀ j, Continuous (F j)) (hH : Continuous H)
    {u : ℕ → Phase d → ℝ} {v : Phase d → ℝ}
    (hu : ∀ j, Continuous (u j)) (hbu : ∀ j, ∃ C, ∀ z, ‖u j z‖ ≤ C)
    (hv : Continuous v) {Cv : ℝ} (hbv : ∀ z, ‖v z‖ ≤ Cv)
    (happrox : Tendsto (fun j => eLpNorm (fun z => u j z - v z) 2 (densMeas f₀)) atTop (𝓝 0))
    (h0 : ∀ j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => Q N {Z | ε ≤ |F j (ζN N Z) - initFluct f₀ N (u j) Z|}) atTop (𝓝 0))
    (h1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => Q N {Z | ε ≤ |H (ζN N Z) - initFluct f₀ N v Z|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun j ω => F j (ζ ω)) atTop (fun ω => H (ζ ω)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have he : 0 < ε / 6 := by positivity
  let A (j N : ℕ) := {Z | ε / 6 ≤ |initFluct f₀ N (u j) Z - initFluct f₀ N v Z|}
  have hm (j N : ℕ) : MeasurableSet (A j N) := by
    apply measurableSet_le measurable_const
    unfold initFluct
    fun_prop
  have hlim := ENNReal.Tendsto.div_const happrox (Or.inr (ENNReal.ofReal_pos.mpr he).ne')
  rw [ENNReal.zero_div] at hlim
  have hp (j : ℕ) : ∀ᶠ N in atTop, prodLaw f₀ N (A j N) ≤
      eLpNorm (fun z => u j z - v z) 2 (densMeas f₀) / ENNReal.ofReal (ε / 6) := by
    obtain ⟨_,hb⟩ := hbu j
    filter_upwards [eventually_gt_atTop 0] with N hN using
      initFluct_tail hf (hu j) hb hv hbv hN he
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  obtain ⟨δ,hδ,hδa⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ + δ < a := by
    have hh : Tendsto (fun x : ℝ≥0∞ => x + x + x) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ≥0∞ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hi.add hi).add hi
    exact ((eventually_mem_nhdsWithin).and (hh.eventually_lt_const ha)).exists
  filter_upwards [contiguous_transfer hc A hm hlim hp hδ] with j hj
  let O : Set X := {x | ε / 2 < |F j x - H x|}
  have ho : IsOpen O := isOpen_lt continuous_const ((hF j).sub hH).abs
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hpath.tendsto ho
  change (P.map ζ) O ≤ liminf (fun N => ((Q N).map (ζN N)) O) l at hh
  rw [Measure.map_apply_of_aemeasurable hpath.aemeasurable_limit ho.measurableSet] at hh
  refine lt_of_le_of_lt ((measure_mono ?_).trans (hh.trans ?_)) hδa
  · intro ω hω
    change ε ≤ ‖F j (ζ ω) - H (ζ ω)‖ at hω
    rw [Real.norm_eq_abs] at hω
    exact lt_of_lt_of_le (half_lt_self hε) hω
  refine le_trans (liminf_le_limsup) (limsup_le_of_le (h := ?_))
  apply Eventually.filter_mono hl
  filter_upwards [hj, (h0 j _ he).eventually_lt_const hδ, (h1 _ he).eventually_lt_const hδ]
    with N hA hB hC
  rw [Measure.map_apply_of_aemeasurable (hpath.forall_aemeasurable N) ho.measurableSet]
  let B := {Z | ε / 6 ≤ |F j (ζN N Z) - initFluct f₀ N (u j) Z|}
  let C := {Z | ε / 6 ≤ |H (ζN N Z) - initFluct f₀ N v Z|}
  refine (measure_mono (t := (B ∪ A j N) ∪ C) ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hB.le hA.le)) hC.le))
  intro Z hZ
  change ε / 2 < |F j (ζN N Z) - H (ζN N Z)| at hZ
  by_contra h
  simp only [B,A,C, mem_union, mem_ofPred_eq, not_or, not_le] at h
  rcases h with ⟨⟨h₁,h₂⟩,h₃⟩
  rw [abs_lt] at h₁ h₂ h₃
  exact hZ.not_ge (abs_le.2 (by constructor <;> linarith))

variable {d : ℕ} {q : ℝ} {T : ℝ≥0} {K : Pos d → Pos d}
  {w f₀ : Phase d → ℝ} {s CK : ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
  {ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : Ω → C(Icc (0 : ℝ) T, Hq d q)}

/-- C2 holds for every weak subsequential path limit. -/
theorem c2_of_linearization
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hc : ContiguousTo Q (fun N => prodLaw f₀ N))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (hpath : TendstoInDistribution ζN l ζ Q P)
    (h0 : ∀ (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g), ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N g Z|}) atTop (𝓝 0))
    (hlin : ∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g) (G : Icc (0 : ℝ) t → Phase d → ℝ),
        BackwardSolves K T (fun t => f t) Zf t g G →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N (G ⟨0, le_rfl, t.2.1⟩) Z|}) atTop (𝓝 0)) :
      (∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
          (hgc : HasCompactSupport g),
        ∃ G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G ∧
          (∀ G', BackwardSolves K T (fun t => f t) Zf t g G' → G' = G) ∧
          (∃ u : ℕ → Phase d → ℝ, (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j)) ∧
            (∀ j, HasCompactSupport (u j)) ∧
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0)) ∧
          ∀ (u : ℕ → Phase d → ℝ) (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j))
            (huc : ∀ j, HasCompactSupport (u j)),
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0) →
            TendstoInMeasure P
              (fun j ω => pairing ((ζ ω ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ))
                (realTest (u j) (hu j) (huc j)))
              atTop
              (fun ω => pairing ((ζ ω t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc))) := by
  intro t g hg hgc
  obtain ⟨G,hG,huniq⟩ := linBackward_existsUnique hd hK2 hs hKb hr hw hf hT hsol hZ t g hg hgc
  let a : Icc (0:ℝ) t := ⟨0,le_rfl,t.2.1⟩
  obtain ⟨C,hC⟩ := hG.2.1
  have hb : ∀ z, ‖G a z‖ ≤ C := fun z => (Real.norm_eq_abs _).trans_le (hC _ z).1
  have hGc := (hG.1 a).continuous
  refine ⟨G,hG,huniq, exists_compact_smooth_approx hf.1 hGc hb,?_⟩
  intro u hu huc huL
  refine extension_of_linearization (d := d) (X := C(Icc (0 : ℝ) T, Hq d q))
    (u := u) (v := G a) (Cv := C)
    (F := fun j ξ => pairing ((ξ ⟨0,le_rfl,T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ))
      (realTest (u j) (hu j) (huc j)))
    (H := fun ξ => pairing ((ξ t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc))
    hf.1 hc hl hpath
    (fun j => continuous_eval_pair ⟨0,le_rfl,T.2⟩ (realTest (u j) (hu j) (huc j)))
    (continuous_eval_pair t (realTest g hg hgc)) (fun j => (hu j).continuous)
    (fun j => (huc j).exists_bound_of_continuous (hu j).continuous) hGc hb huL
    (fun j => h0 _ (hu j) (huc j)) (hlin t g hg hgc G hG)

#print axioms extension_of_linearization
#print axioms c2_of_linearization
end KineticRiesz.Pro.Fluct
