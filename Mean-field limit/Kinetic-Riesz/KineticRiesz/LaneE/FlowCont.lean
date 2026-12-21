module

public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneB.Glaeser

/-!
# Lane E checked helper: node linBackward#meas (a), joint continuity of the two-time flow

Route: ODE uniqueness (`Glaeser.ode_eqOn`, D) gives the cocycle `Z_{b,a} = Z_{b,c} ∘ Z_{c,a}`;
`linBackward_flowC1` gives a uniform Lipschitz bound in `z`; then
`‖Z_{b,a} z - Z_{b₀,a₀} z₀‖ ≤ C (‖z - z₀‖ + ‖γ a₀ - γ a‖) + ‖γ b - γ b₀‖` with
`γ u = Z_{u,a₀} z₀` continuous.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.LaneE

/-- linBackward#meas (a) (l.3252-3256): the two-time flow is jointly continuous in
`(b, a, z)`. -/
theorem linBackward_flow_continuous {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) :
    Continuous fun p : Icc (0 : ℝ) T × Icc (0 : ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2 := by
  obtain ⟨C₀, hC₀⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  obtain ⟨C, hC⟩ := linBackward_flowC1 hd hK2 hs hKb hr hw hf hT hsol hZ
  set F : ℝ → Pos d → Pos d := fun r => vlasovForce K (f r) with hFdef
  -- the force is `C₀`-Lipschitz, so the phase field is Lipschitz
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith C₀ (F u) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hC₀ u hu).1.differentiable one_ne_zero) fun x => by
      have := ((hC₀ u hu).2.1 x).2
      exact_mod_cast this
  set V : ℝ → Phase d → Phase d := fun u p => (p.2, F u p.1) with hV
  have hVL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith (max 1 C₀) (V u) := fun u hu =>
    KineticRiesz.LaneA.phaseField_lipschitz (hFL u hu)
  have hp : ∀ r (hr : r ∈ Icc (0 : ℝ) T), projIcc (0 : ℝ) T T.2 r = ⟨r, hr⟩ := fun r hr =>
    projIcc_of_mem T.2 hr
  have hpa : ∀ c : Icc (0 : ℝ) T, projIcc (0 : ℝ) T T.2 c = c := fun c => projIcc_val T.2 c
  have hpath : ∀ (a : Icc (0 : ℝ) T) y, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r : ℝ => Zf (projIcc 0 (T : ℝ) T.2 r) a y)
        (V r ((fun r : ℝ => Zf (projIcc 0 (T : ℝ) T.2 r) a y) r)) (Icc 0 T) r := by
    intro a y r hr
    have := (hZ a y).2 ⟨r, hr⟩
    simp only [hV, hp r hr]
    exact this
  -- cocycle
  have hcoc : ∀ (b a c : Icc (0 : ℝ) T) z, Zf b a z = Zf b c (Zf c a z) := by
    intro b a c z
    have := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hVL (hpath a z) (hpath c (Zf c a z))
      c.2 (by simp only [hpa c, (hZ c _).1]) b.2
    simpa only [hpa b] using this
  -- uniform Lipschitz bound in `z`
  have hlip : ∀ (b a : Icc (0 : ℝ) T) z z', ‖Zf b a z - Zf b a z'‖ ≤ C * ‖z - z'‖ := by
    intro b a z z'
    obtain ⟨h1, h2, -, -⟩ := hC a b
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (h1.differentiable one_ne_zero) x) (fun x _ => h2 x) trivial trivial
  -- continuity of `u ↦ Zf u a₀ z₀`
  have hγ : ∀ (a : Icc (0 : ℝ) T) z, Continuous fun u : Icc (0 : ℝ) T => Zf u a z := by
    intro a z
    have hco : ContinuousOn (fun r : ℝ => Zf (projIcc 0 (T : ℝ) T.2 r) a z) (Icc 0 T) :=
      fun r hr => (hpath a z r hr).continuousWithinAt
    have := (continuousOn_iff_continuous_domRestrict.1 hco)
    refine this.congr fun u => ?_
    simp only [domRestrict_apply, hpa u]
  have hC0 : 0 ≤ C := by
    have := hlip ⟨0, le_rfl, T.2⟩ ⟨0, le_rfl, T.2⟩ (0 : Phase d) (0 : Phase d)
    have h2 := (hC ⟨0, le_rfl, T.2⟩ ⟨0, le_rfl, T.2⟩).2.1 0
    exact (norm_nonneg _).trans h2
  rw [continuous_iff_continuousAt]
  rintro ⟨b₀, a₀, z₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set g : Icc (0 : ℝ) T → Phase d := fun u => Zf u a₀ z₀ with hg
  have hgc : Continuous g := hγ a₀ z₀
  have hga : g a₀ = z₀ := (hZ a₀ z₀).1
  set R : Icc (0 : ℝ) T × Icc (0 : ℝ) T × Phase d → ℝ := fun q =>
    C * (‖q.2.2 - z₀‖ + ‖g a₀ - g q.2.1‖) + ‖g q.1 - g b₀‖ with hR
  have hRc : Continuous R := by
    simp only [hR]
    fun_prop
  have hR0 : R (b₀, a₀, z₀) = 0 := by simp [hR]
  have hRt : Tendsto R (𝓝 (b₀, a₀, z₀)) (𝓝 0) := by
    have := hRc.tendsto (b₀, a₀, z₀)
    rwa [hR0] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hRt
  obtain ⟨b, a, z⟩ := q
  simp only [hR]
  have e1 : Zf b a₀ z₀ = Zf b a (Zf a a₀ z₀) := hcoc b a₀ a z₀
  calc ‖Zf b a z - Zf b₀ a₀ z₀‖
      ≤ ‖Zf b a z - Zf b a (Zf a a₀ z₀)‖ + ‖Zf b a₀ z₀ - Zf b₀ a₀ z₀‖ := by
        rw [e1]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ‖z - Zf a a₀ z₀‖ + ‖g b - g b₀‖ := add_le_add (hlip b a _ _) le_rfl
    _ ≤ C * (‖z - z₀‖ + ‖g a₀ - g a‖) + ‖g b - g b₀‖ := by
        gcongr
        rw [hga]
        calc ‖z - Zf a a₀ z₀‖ = ‖(z - z₀) + (z₀ - g a)‖ := by simp [hg]
          _ ≤ _ := norm_add_le _ _

end KineticRiesz.LaneE
