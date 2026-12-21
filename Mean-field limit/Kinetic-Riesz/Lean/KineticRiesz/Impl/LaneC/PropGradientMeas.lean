module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Frozen.LaneC.Sec2.Tfine
public import KineticRiesz.Impl.LaneC.LemPairTime
public import KineticRiesz.Impl.LaneC.PropGradientColor
public import KineticRiesz.Frozen.LaneC.Sec2.Vshift
public import KineticRiesz.Frozen.LaneC.Sec2.Xtilde

/-!
# prop:gradient node G12 (measurability, watch point W1), part Q

`eLpNorm` of a function that is not a.e. strongly measurable is `∞` in the pinned Mathlib, so the
provider needs measurability of `Z ↦ Q`. Here: joint continuity of `B_i^{ij}` on `[0,T] × 𝔻^N`,
continuity of `U, V, X̃` in the configuration, joint measurability of the `u`-integrand of eq:Qgrad,
and measurability of `Qgrad` and of its colour restrictions `QgradCol`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A parametric interval integral is measurable in the parameter when the integrand agrees on
`Ioc a b` with a jointly measurable function. -/
theorem measurable_intervalIntegral_of_eqOn {X : Type*} [MeasurableSpace X] {F : X → ℝ → ℝ}
    {G : X × ℝ → ℝ} (hG : Measurable G) {a b : ℝ} (hab : a ≤ b)
    (hFG : ∀ x, ∀ u ∈ Ioc a b, F x u = G (x, u)) :
    Measurable fun x => ∫ u in a..b, F x u := by
  have e : (fun x => ∫ u in a..b, F x u) = fun x => ∫ u, G (x, u) ∂(volume.restrict (Ioc a b)) := by
    funext x
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc (hFG x)
  rw [e]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable

/-- Evaluation of a measurable family of linear maps at a measurable vector (finite dimensions). -/
theorem measurable_clm_eval {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A : α → E →L[ℝ] F} {v : α → E} (hA : Measurable A) (hv : Measurable v) :
    Measurable fun q => A q (v q) :=
  (isBoundedBilinearMap_apply.continuous.measurable).comp (hA.prodMk hv)

/-- Joint measurability of the shape of the `u`-integrand of eq:Qgrad. -/
theorem measurable_qShape {N : ℕ} {S : ℝ → Phase d → Pos d} (hS : Measurable (Function.uncurry S))
    {fl : ℝ → Phase d → Phase d} (hfl : Continuous (Function.uncurry fl))
    {Xd : ℝ × Config d N → Pos d} (hXd : Continuous Xd) {V : Config d N → Pos d} (hV : Measurable V)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (g : Pos d → Pos d) (m i : Fin N) :
    Measurable fun q : Config d N × ℝ => ξ q.2 *
      inner ℝ (S q.2 (fl q.2 (q.1 m))) ((fderiv ℝ g (Xd (q.2, q.1))) (P q.2 (q.1 i) (V q.1))) := by
  have hPm : Measurable (Function.uncurry P) := hP.measurable
  have hfl' : Measurable fun q : Config d N × ℝ => fl q.2 (q.1 m) :=
    (hfl.comp (continuous_snd.prodMk ((continuous_apply m).comp continuous_fst))).measurable
  have hSm : Measurable fun q : Config d N × ℝ => S q.2 (fl q.2 (q.1 m)) :=
    hS.comp (measurable_snd.prodMk hfl')
  have hPq : Measurable fun q : Config d N × ℝ => P q.2 (q.1 i) :=
    hPm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hPv : Measurable fun q : Config d N × ℝ => P q.2 (q.1 i) (V q.1) :=
    measurable_clm_eval hPq (hV.comp measurable_fst)
  have hD : Measurable fun q : Config d N × ℝ => fderiv ℝ g (Xd (q.2, q.1)) :=
    (measurable_fderiv ℝ g).comp (hXd.comp (continuous_snd.prodMk continuous_fst)).measurable
  exact (hξ.comp measurable_snd).mul (hSm.inner (measurable_clm_eval hD hPv))


/-- Clamping the time through `projIcc` turns joint continuity on `[0,T] × X` into continuity. -/
theorem continuous_clamp {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {T : ℝ≥0}
    {F : ℝ × X → E} (hF : ContinuousOn F (Icc 0 (T : ℝ) ×ˢ univ)) :
    Continuous fun q : X × ℝ => F ((projIcc 0 (T : ℝ) T.2 q.2 : ℝ), q.1) := by
  have hm : Continuous fun q : X × ℝ => (((projIcc 0 (T : ℝ) T.2 q.2 : ℝ), q.1) : ℝ × X) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk continuous_fst
  exact hF.comp_continuous hm fun q => ⟨(projIcc 0 (T : ℝ) T.2 q.2).2, mem_univ _⟩

/-- `continuous_clamp` composed with continuous maps (stated for an opaque `F`). -/
theorem continuous_clamp_comp {Y X E : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace E] {T : ℝ≥0} {F : ℝ × X → E} (hF : ContinuousOn F (Icc 0 (T : ℝ) ×ˢ univ))
    {g : Y → X} {τ : Y → ℝ} (hg : Continuous g) (hτ : Continuous τ) :
    Continuous fun y => F ((projIcc 0 (T : ℝ) T.2 (τ y) : ℝ), g y) :=
  (continuous_clamp hF).comp (hg.prodMk hτ)

/-- Parametric interval integrals over `[a,t] ⊆ [0,T]` of fields jointly continuous on `[0,T] × X`. -/
theorem intervalIntegral_continuous_of_continuousOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ≥0} {F : ℝ × X → E}
    (hF : ContinuousOn F (Icc 0 (T : ℝ) ×ˢ univ)) {t a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous fun x : X => ∫ w in a..t, c w • F (w, x) := by
  have hg : Continuous (Function.uncurry fun (x : X) (w : ℝ) =>
      c (projIcc 0 (T : ℝ) T.2 w : ℝ) • F ((projIcc 0 (T : ℝ) T.2 w : ℝ), x)) :=
    (hc.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).smul
      (continuous_clamp hF)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a t).congr ?_
  intro x
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [uIcc_of_le hat] at hw
  have e : (projIcc 0 (T : ℝ) T.2 w : ℝ) = w :=
    congrArg Subtype.val (projIcc_of_mem _ ⟨ha.trans hw.1, hw.2.trans ht⟩)
  simp only [e]

/-- Sections of a jointly continuous family on `S × univ`. -/
theorem continuousOn_section {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {S : Set ℝ}
    {F : ℝ × X → E} (hF : ContinuousOn F (S ×ˢ univ)) (x : X) :
    ContinuousOn (fun w => F (w, x)) S :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hw => ⟨hw, mem_univ _⟩

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- `(w, Z) ↦ B_i^{ij}(w)` is jointly continuous on `[0,T] × 𝔻^N`. -/
theorem Bfield_continuousOn (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) (t : ℝ) :
    ContinuousOn (fun q : ℝ × Config d N => Bfield K χ r₀ M δ H α f Zf src q.2 i j t q.1)
      (Icc 0 (T : ℝ) ×ˢ univ) := by
  have hfl := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have hlab : ∀ m : Fin N, IsParamC1On (Icc 0 (T : ℝ)) fun w (Z : Config d N) =>
      flowAt Zf w t (Z m) := fun m =>
    hfl.comp (IsParamC1On.of_contDiff
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) m).contDiff)
  have h : IsParamC1On (Icc 0 (T : ℝ)) fun w (Z : Config d N) =>
      Bfield K χ r₀ M δ H α f Zf src Z i j t w := by
    unfold Bfield
    refine IsParamC1On.smul_time continuousOn_const (IsParamC1On.sum _ fun m _ => ?_)
    exact Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM (N : ℝ) δ H α (hlab i) (hlab m)
  exact h.1

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- A time integral over `[a, t] ⊆ [0,T]` of `c(w) B(Z, w)`, `c` continuous, is continuous in `Z`. -/
theorem Bfield_integral_continuous (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N)
    {t a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous fun Z : Config d N =>
      ∫ w in a..t, c w • Bfield K χ r₀ M δ H α f Zf src Z i j t w :=
  intervalIntegral_continuous_of_continuousOn
    (Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j t) ha hat ht hc

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
theorem Ushift_continuous (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous fun Z : Config d N => Ushift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Ushift
  exact Bfield_integral_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j
    (a := max (t - H) 0) (le_max_right _ _) (max_le (by linarith) ht.1) ht.2 (by fun_prop)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
theorem Vshift_continuous (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous fun Z : Config d N => Vshift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Vshift
  have := Bfield_integral_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j
    (a := max (t - H) 0) (le_max_right _ _) (max_le (by linarith) ht.1) ht.2 (c := fun _ => (1 : ℝ)) continuous_const
  simp only [one_smul] at this
  exact this.const_smul (H⁻¹ : ℝ)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- `(u, Z) ↦ X̃_i(u)` is jointly continuous. -/
theorem Xtilde_continuous (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) (ζ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous fun q : ℝ × Config d N => Xtilde K χ r₀ M δ H α f Zf src q.2 i j ζ t q.1 := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hU := Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ht
  unfold Xtilde
  refine continuous_fst.comp (hfc.comp (continuous_fst.prodMk (continuous_const.prodMk ?_)))
  refine ((continuous_apply i).comp continuous_snd).fst.prodMk ?_
  exact ((continuous_apply i).comp continuous_snd).snd.sub ((hU.comp continuous_snd).const_smul ζ)


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- The displayed field `A_i^{ij}` is continuous in the configuration. -/
theorem Afield_continuous (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (Achoice : Bool) :
    Continuous fun Z : Config d N => Afield K χ r₀ M δ H α f Zf src Z i j t Achoice := by
  cases Achoice
  · exact (Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ht).const_smul
      (H⁻¹ : ℝ)
  · exact Vshift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ht

include hd hs hK2 hKb hr hw hf₀ hsol hZ in
/-- `(u, z) ↦ ψ(a_u(z)/b) ℓ_{π u}(z)` is Borel (`π` the projection onto `[0,T]`). -/
theorem regScore_proj_measurable {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b) :
    Measurable fun p : ℝ × Phase d =>
      ψ (aAt a₀ Zf p.1 p.2 / b) • velScore (f (projIcc 0 (T : ℝ) T.2 p.1)) p.2 := by
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u hu).2.1 x).1
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hvS := KineticRiesz.Impl.LaneC.LemPairAux.velScore_proj_measurable
    (KineticRiesz.Impl.LaneC.LemPairAux.f_proj_continuous hf₀ hsol hZ hFL hFB hKm)
    fun t ht => ((hsol.regular t ht).1.differentiable one_ne_zero)
  obtain ⟨La, hLa⟩ := ha₀L
  have haJ : Continuous fun p : ℝ × Phase d => aAt a₀ Zf p.1 p.2 :=
    hLa.continuous.comp (KineticRiesz.Impl.LaneC.LemPairAux.flowZero_continuous hZ hFL hFB)
  have hψc : Continuous fun p : ℝ × Phase d => ψ (aAt a₀ Zf p.1 p.2 / b) :=
    hψ.1.continuousOn.comp_continuous (haJ.div_const b) fun p =>
      mem_Ici.2 (div_nonneg (ha₀01 _).1 hb.le)
  exact hψc.measurable.smul hvS

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Measurability in the configuration of one pair term of eq:Qgrad (displayed field with sources
`S`, shifts with sources `keep`). -/
theorem measurable_pairIntegral {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ : ℝ) {H : ℝ} (hH : 0 < H) (α r ζ : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀)
    (hu₀t : u₀ ≤ t) {N : ℕ} (keep S : Finset (Fin N)) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (Achoice scoreAt orient : Bool) (i j : Fin N) :
    Measurable fun Z : Config d N => ∫ u in u₀..t,
      qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
        (Afield K χ r₀ M δ H α f Zf S Z i j t Achoice) u := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfl : Continuous (Function.uncurry fun (u : ℝ) (z : Phase d) => flowAt Zf u t z) :=
    hfc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hX := fun (a c : Fin N) =>
    Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α keep a c ζ ht
  set Xd : ℝ × Config d N → Pos d := fun q =>
    if orient then
      Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1
    else
      Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1
    with hXd
  have hXdc : Continuous Xd := by
    cases orient
    · exact (hX j i).sub (hX i j)
    · exact (hX i j).sub (hX j i)
  have hG := measurable_qShape
    (S := fun u z => ψ (aAt a₀ Zf u z / b) • velScore (f (projIcc 0 (T : ℝ) T.2 u)) z)
    (regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀L ha₀01
      hψ hb) hfl hXdc
    (Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α S i j ht Achoice).measurable
    hP hξ (Kr K χ r) (if scoreAt then i else j) i
  refine measurable_intervalIntegral_of_eqOn hG hu₀t fun Z u hu => ?_
  have e : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem _ ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩)
  simp only [qIntegrand, e, hXd]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G12 (second range).** `Z ↦ Q` is Borel. -/
theorem measurable_Qgrad {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ : ℝ) {H : ℝ} (hH : 0 < H) (α r h ζ : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀)
    (hu₀t : u₀ ≤ t) {N : ℕ} (keep : Finset (Fin N)) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (Achoice scoreAt orient : Bool) :
    Measurable fun Z : Config d N =>
      Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z := by
  simp_rw [Qgrad_eq_sum_qIntegrand]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  exact measurable_pairIntegral hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀L ha₀01 hψ hb δ hH α r ζ
    ht hu₀ hu₀t keep keep hξ hP Achoice scoreAt orient i j

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G12 (colour restrictions).** `Z ↦ Q_col` is Borel. -/
theorem measurable_QgradCol {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ : ℝ) {H : ℝ} (hH : 0 < H) (α r h ζ : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀)
    (hu₀t : u₀ ≤ t) {N : ℕ} (keep : Finset (Fin N)) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (Achoice scoreAt orient : Bool) (I₀ I₁ I₂ : Finset (Fin N)) :
    Measurable fun Z : Config d N =>
      QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₀ I₁ I₂ Z := by
  unfold QgradCol
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  exact measurable_pairIntegral hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀L ha₀01 hψ hb δ hH α r ζ
    ht hu₀ hu₀t keep I₂ hξ hP Achoice scoreAt orient i j

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- G3 side condition `hL`: the single-source field `w ↦ L♮_w(z_i(w), z_k(w))` is interval
integrable on `[t₀, t]`. -/
theorem Lsharp_intervalIntegrable (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ} (Z : Config d N)
    (i k : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun w =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) volume
        (max (t - H) 0) t := by
  have hfl := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have hlab : ∀ m : Fin N, IsParamC1On (Icc 0 (T : ℝ)) fun w (Z : Config d N) =>
      flowAt Zf w t (Z m) := fun m =>
    hfl.comp (IsParamC1On.of_contDiff
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) m).contDiff)
  have hc := (Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM (N : ℝ) δ H α (hlab i) (hlab k)).1
  refine ((continuousOn_section hc Z).mono ?_).intervalIntegrable
  rw [uIcc_of_le (max_le (by linarith [ht.1]) ht.1)]
  exact Icc_subset_Icc (le_max_right _ _) ht.2

include hd hs hK2 hKb hr hw hf₀ hsol hZ in
/-- The cut-off score is bounded on `[0,T] × 𝔻` for each fixed `b > 0` (`0` when `b ≥ 1`). -/
theorem regScore_bdd {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ}
    (hb : 0 < b) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤ Cs := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  rcases le_or_gt 1 b with hb1 | hb1
  · refine ⟨0, le_rfl, fun u _ z => ?_⟩
    have h0 : ψ (aAt a₀ Zf u z / b) = 0 := hψ.2.2.1 _
      ⟨div_nonneg (ha01 u z).1 hb.le, (div_le_one hb).2 ((ha01 u z).2.trans hb1)⟩
    rw [h0, zero_smul, norm_zero]
  · obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
      hZ hψ
    refine ⟨max C 0 * b⁻¹, by positivity, fun u hu z => ?_⟩
    have h2 := (hC b ⟨hb, hb1.le⟩ u hu).2.1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h2
    refine h2.trans ?_
    have hσ : (aAt a₀ Zf u z + b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith [(ha01 u z).1])
    have hσ0 : 0 ≤ (aAt a₀ Zf u z + b)⁻¹ := inv_nonneg.2 (by linarith [(ha01 u z).1])
    calc C * (aAt a₀ Zf u z + b)⁻¹ ≤ max C 0 * (aAt a₀ Zf u z + b)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0
      _ ≤ max C 0 * b⁻¹ := mul_le_mul_of_nonneg_left hσ (le_max_right _ _)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- G3 side condition `hq`: the `u`-integrand of eq:Qgrad is interval integrable on `[u₀, t]` for
every displayed vector `v`. -/
theorem qIntegrand_intervalIntegrable {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ}
    (hb : 0 < b) (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {r : ℝ} (hrpos : 0 < r) (ζ : ℝ) {t u₀ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (keep : Finset (Fin N))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (hP1 : ∀ u z, ‖P u z‖ ≤ 1) (scoreAt orient : Bool) (Z : Config d N) (i j : Fin N) (v : Pos d) :
    IntervalIntegrable
      (qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v) volume u₀ t := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfl : Continuous (Function.uncurry fun (u : ℝ) (z : Phase d) => flowAt Zf u t z) :=
    hfc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hX := fun (a c : Fin N) =>
    Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α keep a c ζ ht
  set Xd : ℝ × Config d N → Pos d := fun q =>
    if orient then
      Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1
    else
      Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1
    with hXd
  have hXdc : Continuous Xd := by
    cases orient
    · exact (hX j i).sub (hX i j)
    · exact (hX i j).sub (hX j i)
  have hG := measurable_qShape
    (S := fun u z => ψ (aAt a₀ Zf u z / b) • velScore (f (projIcc 0 (T : ℝ) T.2 u)) z)
    (regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀.1 ha₀.2.1 hψ hb) hfl hXdc
    (measurable_const (a := v)) hP hξ (Kr K χ r) (if scoreAt then i else j) i
  have hGZ := hG.comp ((measurable_const (a := Z)).prodMk measurable_id)
  have hEq : ∀ u ∈ Ioc u₀ t,
      qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v u =
        ξ u * inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z (if scoreAt then i else j))) / b) •
          velScore (f (projIcc 0 (T : ℝ) T.2 u)) (flowAt Zf u t (Z (if scoreAt then i else j))))
          ((fderiv ℝ (Kr K χ r) (Xd (u, Z))) (P u (Z i) v)) := by
    intro u hu
    have e : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩)
    simp only [qIntegrand, e, hXd]
  obtain ⟨Cs, hCs0, hCs⟩ := regScore_bdd hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ hb
  obtain ⟨B, hB0, hB⟩ := Kr_bdd_lip hK2 hχ hrpos (K := K)
  have hlip : LipschitzWith ⟨B, hB0⟩ (Kr K χ r) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact (hB x y).2
  have hDK : ∀ y, ‖fderiv ℝ (Kr K χ r) y‖ ≤ B := fun y => norm_fderiv_le_of_lipschitz ℝ hlip
  have : IsFiniteMeasure (volume.restrict (Ioc u₀ t)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀t]
  refine Integrable.of_bound (C := Cs * (B * ‖v‖)) ?_ ?_
  · refine hGZ.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hEq u hu).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
    simp only [qIntegrand, norm_mul, Real.norm_eq_abs]
    have h1 := hCs u huT (flowAt Zf u t (Z (if scoreAt then i else j)))
    have h2 : ‖(fderiv ℝ (Kr K χ r) (if orient then
        Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
      else Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u))
        (P u (Z i) v)‖ ≤ B * ‖v‖ := by
      refine ((fderiv ℝ (Kr K χ r) _).le_opNorm _).trans ?_
      refine mul_le_mul (hDK _) (((P u (Z i)).le_opNorm v).trans ?_) (norm_nonneg _) hB0
      exact (mul_le_mul_of_nonneg_right (hP1 u (Z i)) (norm_nonneg v)).trans (by rw [one_mul])
    calc |ξ u| * |inner ℝ _ _| ≤ 1 * (Cs * (B * ‖v‖)) := by
          refine mul_le_mul (hξ1 u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) zero_le_one
          exact mul_le_mul h1 h2 (norm_nonneg _) hCs0
      _ = Cs * (B * ‖v‖) := one_mul _

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- `(u, Z) ↦ E_i^{ij}(u)` agrees on `[0,T]` with a jointly continuous function. -/
theorem Eshift_eq_continuous (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ E : ℝ × Config d N → Pos d, Continuous E ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ Z : Config d N,
      Eshift K χ r₀ M δ H α f Zf src Z i j t u = E (u, Z) := by
  obtain ⟨-, hfc, hJ, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hB := Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j t
  set F : ℝ × Config d N → ℝ → Pos d := fun x w =>
    velJacAt Zf x.1 w (flowAt Zf w t (x.2 i))
      (Bfield K χ r₀ M δ H α f Zf src x.2 i j t (projIcc 0 (T : ℝ) T.2 w : ℝ)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hz : Continuous fun q : (ℝ × Config d N) × ℝ => flowAt Zf q.2 t (q.1.2 i) :=
      hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))
    have hD : Continuous fun q : (ℝ × Config d N) × ℝ =>
        fderiv ℝ (flowAt Zf q.1.1 q.2) (flowAt Zf q.2 t (q.1.2 i)) :=
      hJ.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk hz))
    have hV : Continuous fun q : (ℝ × Config d N) × ℝ =>
        velJacAt Zf q.1.1 q.2 (flowAt Zf q.2 t (q.1.2 i)) :=
      continuous_const.clm_comp (hD.clm_comp continuous_const)
    have hB' : Continuous fun q : (ℝ × Config d N) × ℝ =>
        Bfield K χ r₀ M δ H α f Zf src q.1.2 i j t (projIcc 0 (T : ℝ) T.2 q.2 : ℝ) :=
      continuous_clamp_comp (F := fun q : ℝ × Config d N =>
          Bfield K χ r₀ M δ H α f Zf src q.2 i j t q.1) hB
        (g := fun q : (ℝ × Config d N) × ℝ => q.1.2) (τ := fun q => q.2)
        (continuous_snd.comp continuous_fst) continuous_snd
    exact hV.clm_apply hB'
  refine ⟨fun x => ∫ w in t..x.1, F x w, ?_, fun u hu Z => ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := t) hFc continuous_fst
  · rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α src Z i j t u,
      ← intervalIntegral.integral_symm]
    refine intervalIntegral.integral_congr fun w hw => ?_
    have hwT : w ∈ Icc (0 : ℝ) T := by
      rcases le_total u t with h | h
      · rw [uIcc_of_ge h] at hw; exact ⟨hu.1.trans hw.1, hw.2.trans ht.2⟩
      · rw [uIcc_of_le h] at hw; exact ⟨ht.1.trans hw.1, hw.2.trans hu.2⟩
    have e : ((projIcc 0 (T : ℝ) T.2 w : Icc (0 : ℝ) T) : ℝ) = w :=
      congrArg Subtype.val (projIcc_of_mem _ hwT)
    simp only [hF, e]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G12 (third range).** `Z ↦ T_ξ` is Borel, also with the deleted labels frozen at `Zfix`. -/
theorem measurable_Tfine {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ H α : ℝ) {r : ℝ} (hrpos : 0 < r) (h : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (keep src : Finset (Fin N)) {ξ : ℝ → ℝ}
    (hξ : Measurable ξ) (del : Finset (Fin N)) (Zfix : Config d N) :
    Measurable fun Z : Config d N =>
      Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep src ξ
        (fun k => if k ∈ del then Zfix k else Z k) := by
  classical
  have hsub : Measurable fun Z : Config d N => (fun k => if k ∈ del then Zfix k else Z k) := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k ∈ del
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]; exact measurable_pi_apply k
  refine Measurable.comp (g := fun Z : Config d N =>
    Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep src ξ Z) ?_ hsub
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hS := regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀L ha₀01 hψ hb
  have hKr : Continuous (Kr K χ r) :=
    (KineticRiesz.Impl.LaneC.LemFieldderAux.Kr_contDiff hχ hK2 hrpos).continuous
  unfold Tfine
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  refine measurable_const.mul ?_
  obtain ⟨Ei, hEic, hEi⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    i j ht
  obtain ⟨Ej, hEjc, hEj⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    j i ht
  have hfl : ∀ m : Fin N, Continuous fun q : Config d N × ℝ => flowAt Zf q.2 t (q.1 m) := fun m =>
    hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
      ((continuous_apply m).comp continuous_fst)))
  have hXd : Continuous fun q : Config d N × ℝ =>
      ((flowAt Zf q.2 t (q.1 i)).1 + Ei (q.2, q.1)) - ((flowAt Zf q.2 t (q.1 j)).1 + Ej (q.2, q.1)) :=
    (((hfl i).fst).add (hEic.comp (continuous_snd.prodMk continuous_fst))).sub
      (((hfl j).fst).add (hEjc.comp (continuous_snd.prodMk continuous_fst)))
  have hG : Measurable fun q : Config d N × ℝ => ξ q.2 *
      inner ℝ (ψ (aAt a₀ Zf q.2 (flowAt Zf q.2 t (q.1 i)) / b) •
          velScore (f (projIcc 0 (T : ℝ) T.2 q.2)) (flowAt Zf q.2 t (q.1 i)))
        (Kr K χ r (((flowAt Zf q.2 t (q.1 i)).1 + Ei (q.2, q.1)) -
          ((flowAt Zf q.2 t (q.1 j)).1 + Ej (q.2, q.1)))) := by
    refine (hξ.comp measurable_snd).mul (Measurable.inner ?_ (hKr.comp hXd).measurable)
    exact hS.comp (measurable_snd.prodMk (hfl i).measurable)
  refine measurable_intervalIntegral_of_eqOn hG hu₀t fun Z u hu => ?_
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  have e : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem _ huT)
  simp only [Xhat, e, hEi u huT Z, hEj u huT Z]

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
