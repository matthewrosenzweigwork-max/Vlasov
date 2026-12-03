import Mathlib
import TerminalFieldCoulomb.Recovery.ExchRelation
import TerminalFieldCoulomb.Recovery.Assembly
import TerminalFieldCoulomb.Existence.Bridge

/-!
# Exchangeability and law determination (`rec_space_extension`, remaining content)

On an arbitrary probability space, for every standard launch and every global collision-free
solution `(X, V)` of `eq:system`: the pair (launch with continuous noise version, solution paths)
has a relabelling-invariant law (`map_launch_perm`: the initial sample is i.i.d., the noise is a
family of i.i.d. Brownian coordinates, they are independent; `lintegral_tagged_error_eq`: the
solution relation `SolRel` is a Borel set with functional fibres, so two measures concentrated on it
with equal first marginal coincide).  Consequently the tagged squared errors of any two particles
have the same expectation.  No exchangeability is assumed.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence

section Generic

theorem measurePreserving_perm_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β] (μ : Measure β)
    [SigmaFinite μ] (τ : Equiv.Perm ι) :
    MeasurePreserving (fun (x : ι → β) (i : ι) => x (τ i)) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) τ.symm
  have e : (fun (x : ι → β) (i : ι) => x (τ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => β) τ.symm) := by
    funext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [e]
  exact h

/-- The law of an independent identically distributed family is invariant under relabelling. -/
theorem map_perm_of_iIndepFun {Ω ι β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [MeasurableSpace β] {f : ι → Ω → β}
    (hm : ∀ i, AEMeasurable (f i) P) (hind : iIndepFun f P)
    (hid : ∀ i j, P.map (f i) = P.map (f j)) (τ : Equiv.Perm ι) :
    P.map (fun ω i => f (τ i) ω) = P.map (fun ω i => f i ω) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · congr 1
    funext ω i
    exact isEmptyElim i
  set μ : Measure β := P.map (f i0) with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, Measure.map_apply_of_aemeasurable (hm i0) MeasurableSet.univ]; simp⟩
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map hm).1 hind
  have hid' : ∀ i, P.map (f i) = μ := fun i => hid i i0
  simp only [hid'] at h1
  have hmeas : AEMeasurable (fun ω i => f i ω) P := aemeasurable_pi_iff.2 hm
  have e : (fun ω i => f (τ i) ω) =
      (fun (x : ι → β) (i : ι) => x (τ i)) ∘ fun ω i => f i ω := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable
    (measurePreserving_perm_pi μ τ).measurable.aemeasurable hmeas, h1,
    (measurePreserving_perm_pi μ τ).map_eq]

/-- The coefficient map of continuous paths. -/
def coeFun {E : Type*} [TopologicalSpace E] (w : C(ℝ≥0, E)) : ℝ≥0 → E := w

theorem measurable_coeFun {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable (coeFun (E := E)) :=
  measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable

theorem comap_coeFun {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [RegularSpace E] :
    MeasurableSpace.comap (coeFun (E := E)) MeasurableSpace.pi =
      (inferInstance : MeasurableSpace C(ℝ≥0, E)) := by
  have h : (inferInstance : MeasurableSpace C(ℝ≥0, E)) = borel C(ℝ≥0, E) := BorelSpace.measurable_eq
  rw [h, ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun t => ?_
  rw [MeasurableSpace.comap_comp]
  have : (borel E) = (inferInstance : MeasurableSpace E) := BorelSpace.measurable_eq.symm
  rw [this]
  rfl

theorem measure_eq_of_map_coeFun {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [RegularSpace E] {μ ν : Measure C(ℝ≥0, E)}
    (h : μ.map coeFun = ν.map coeFun) : μ = ν := by
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap (coeFun (E := E)) MeasurableSpace.pi] s := by
    rw [comap_coeFun]; exact hs
  obtain ⟨B, hB, rfl⟩ := hs'
  rw [← Measure.map_apply measurable_coeFun hB, ← Measure.map_apply measurable_coeFun hB, h]

theorem indepFun_of_coeFun {Ω A E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace A] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [RegularSpace E] {f : Ω → A} {g : Ω → C(ℝ≥0, E)}
    (h : IndepFun f (fun ω => coeFun (g ω)) P) : IndepFun f g P := by
  rw [IndepFun_iff_Indep] at h ⊢
  have e : MeasurableSpace.comap (fun ω => coeFun (g ω)) MeasurableSpace.pi =
      MeasurableSpace.comap g inferInstance := by
    rw [show (fun ω => coeFun (g ω)) = coeFun ∘ g from rfl, ← MeasurableSpace.comap_comp,
      comap_coeFun]
  rwa [e] at h

end Generic

section Construction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- A measurable, everywhere continuous, `Fin N → Space`-valued modification of the noise. -/
theorem exists_noiseModification [IsProbabilityMeasure P] (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    ∃ Wc : Ω → C(ℝ≥0, Cfg N), Measurable Wc ∧ ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω := by
  obtain ⟨W', hW'm, hae, hBF, -⟩ := exists_brownianFiltration hL
  refine ⟨fun ω => ⟨fun t i => WithLp.toLp 2 (fun k => W' t ω (i, k)), ?_⟩, ?_, ?_⟩
  · refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    exact (continuous_apply (i, k)).comp (hBF.cont ω)
  · refine ContinuousMap.measurable_iff_eval.2 fun t => measurable_pi_iff.2 fun i => ?_
    exact (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun k => (measurable_pi_apply (i, k)).comp (hW'm t))
  · filter_upwards [hae] with ω h t i
    have := congrFun (h t) 
    ext k
    exact this (i, k)

theorem noCollPath_of_forall (x : C(ℝ≥0, Cfg N)) (h : ∀ t i j, i ≠ j → x t i ≠ x t j) :
    NoCollPath x := by
  intro n
  have hpair : ∀ p : Fin N × Fin N, ∃ m : ℕ, p.1 ≠ p.2 → ∀ t : ℝ≥0, (t : ℝ) ≤ n →
      1 / ((m : ℝ) + 1) ≤ ‖x t p.1 - x t p.2‖ := by
    rintro ⟨i, j⟩
    by_cases hij : i ≠ j
    · have hK : IsCompact (Icc (0 : ℝ≥0) n) := isCompact_Icc
      have hne : (Icc (0 : ℝ≥0) n).Nonempty := ⟨0, by simp⟩
      have hc : ContinuousOn (fun t => ‖x t i - x t j‖) (Icc (0 : ℝ≥0) n) := by
        have : Continuous fun t => ‖x t i - x t j‖ :=
          ((continuous_apply i).comp x.continuous |>.sub ((continuous_apply j).comp x.continuous)).norm
        exact this.continuousOn
      obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn hne hc
      have hpos : 0 < ‖x t0 i - x t0 j‖ := norm_pos_iff.2 (sub_ne_zero.2 (h t0 i j hij))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨m, fun _ t ht => ?_⟩
      have ht' : t ∈ Icc (0 : ℝ≥0) n := ⟨by simp, by exact_mod_cast ht⟩
      exact hm.le.trans (hmin ht')
    · exact ⟨0, fun h' => absurd (by simpa using hij) h'⟩
  choose m hm using hpair
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine ⟨M, fun t ht i j hij => ?_⟩
  have h1 := hm (i, j) hij t ht
  refine le_trans ?_ h1
  have : (m (i, j) : ℝ) ≤ M := by exact_mod_cast hM (i, j)
  gcongr

/-- The solution paths as a random element of `SPath N`. -/
def solPath {X V : ℝ≥0 → Ω → Fin N → Space}
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) (ω : Ω) :
    SPath N :=
  (⟨fun t => X t ω, continuous_pi fun i => (h ω i).1⟩,
    ⟨fun t => V t ω, continuous_pi fun i => (h ω i).2⟩)

theorem measurable_solPath (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ}
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) :
    Measurable (solPath hS.2.1) := by
  have h1 : ∀ t, Measurable fun ω => (X t ω, V t ω) := fun t =>
    (hS.1 t).mono (launchFiltration_le_ambient hL t) le_rfl
  refine Measurable.prodMk ?_ ?_
  · exact ContinuousMap.measurable_iff_eval.2 fun t => measurable_fst.comp (h1 t)
  · exact ContinuousMap.measurable_iff_eval.2 fun t => measurable_snd.comp (h1 t)

theorem ae_mem_solRel {ν : ℝ} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {Wc : Ω → C(ℝ≥0, Cfg N)}
    (hae : ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω) :
    ∀ᵐ ω ∂P, (((X₀ ω, V₀ ω, Wc ω) : LData N), solPath hS.2.1 ω) ∈ SolRel N ν := by
  filter_upwards [hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hae] with ω h0 hc he hw
  refine ⟨h0.1, h0.2, noCollPath_of_forall _ (fun t i j hij => hc t i j hij), fun k i => ?_⟩
  obtain ⟨_, hx, hv⟩ := he (qseq k) i
  refine ⟨hx, ?_⟩
  show V (qseq k) ω i = V 0 ω i + (∫ s in Icc (0 : ℝ) (qseq k), pairForce N (X s.toNNReal ω) i) +
    Real.sqrt (2 * ν) • Wc ω (qseq k) i
  rw [hw]
  exact hv

end Construction

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

omit [IsProbabilityMeasure P] in
/-- Two pre-Brownian processes on the same space have the same path law on `ℝ≥0 → ℝ`
(uniqueness of projective limits). -/
theorem map_bm_path_eq {B B' : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hB' : IsPreBrownianReal B' P) (hm : ∀ t, Measurable (B t)) (hm' : ∀ t, Measurable (B' t)) :
    P.map (fun ω t => B t ω) = P.map (fun ω t => B' t ω) := by
  have key : ∀ {C : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal C P → (∀ t, Measurable (C t)) →
      IsProjectiveLimit (P.map fun ω t => C t ω) BrownianReal.projectiveFamily := by
    intro C hC hCm I
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.2 hCm)]
    exact (hC.hasLaw I).map_eq
  exact IsProjectiveLimit.unique (key hB hm) (key hB' hm')

theorem map_noise_perm (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {Wc : Ω → C(ℝ≥0, Cfg N)}
    (hWc : Measurable Wc) (hae : ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω) (σ : Equiv.Perm (Fin N)) :
    (P.map Wc).map (permPath σ) = P.map Wc := by
  set Pk : Fin N × Fin 3 → Ω → (ℝ≥0 → ℝ) := fun ik ω t => W ik.1 t ω ik.2 with hPk
  have hcoord : ∀ k : Fin 3, Measurable fun x : Space => x k := fun k =>
    (PiLp.continuous_apply 2 _ k).measurable
  have hPm : ∀ ik, Measurable (Pk ik) := fun ik =>
    measurable_pi_iff.2 fun t => (hcoord ik.2).comp (hL.2.1 ik.1 t)
  have hind : iIndepFun Pk P := hL.2.2.2.1
  have hid : ∀ a b, P.map (Pk a) = P.map (Pk b) := fun a b =>
    map_bm_path_eq (hL.2.2.1 a.1 a.2).toIsPreBrownianReal (hL.2.2.1 b.1 b.2).toIsPreBrownianReal
      (fun t => (hcoord a.2).comp (hL.2.1 a.1 t)) (fun t => (hcoord b.2).comp (hL.2.1 b.1 t))
  have hperm := map_perm_of_iIndepFun (fun a => (hPm a).aemeasurable) hind hid
    (Equiv.prodCongr σ (Equiv.refl (Fin 3)))
  set Pvec : Ω → (Fin N × Fin 3 → ℝ≥0 → ℝ) := fun ω ik => Pk ik ω with hPvec_def
  set Θ : (Fin N × Fin 3 → ℝ≥0 → ℝ) → (ℝ≥0 → Cfg N) :=
    fun v t i => WithLp.toLp 2 (fun k => v (i, k) t) with hΘdef
  have hΘ : Measurable Θ := measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i =>
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun k => (measurable_pi_apply t).comp (measurable_pi_apply (i, k)))
  set ρι : (ℝ≥0 → Cfg N) → (ℝ≥0 → Cfg N) := fun u t j => u t (σ j) with hρι_def
  have hρι : Measurable ρι := measurable_pi_iff.2 fun t =>
    (measurable_perm_pi σ).comp (measurable_pi_apply t)
  have hPvec : Measurable Pvec := measurable_pi_iff.2 hPm
  have hcf : (fun ω => coeFun (Wc ω)) =ᵐ[P] Θ ∘ Pvec := by
    filter_upwards [hae] with ω h
    funext t i
    exact (h t i).trans (by ext k; rfl)
  have hσ : (fun (v : Fin N × Fin 3 → ℝ≥0 → ℝ) (ik : Fin N × Fin 3) =>
      v ((Equiv.prodCongr σ (Equiv.refl (Fin 3))) ik)) = fun v ik => v (σ ik.1, ik.2) := rfl
  apply measure_eq_of_map_coeFun
  have hWc' : Measurable fun ω => coeFun (Wc ω) := measurable_coeFun.comp hWc
  calc ((P.map Wc).map (permPath σ)).map coeFun
      = (P.map (fun ω => coeFun (Wc ω))).map ρι := by
        rw [Measure.map_map measurable_coeFun (measurable_permPath σ),
          show (fun ω => coeFun (Wc ω)) = coeFun ∘ Wc from rfl,
          ← Measure.map_map measurable_coeFun hWc, Measure.map_map hρι measurable_coeFun]
        rfl
    _ = (P.map (Θ ∘ Pvec)).map ρι := by rw [Measure.map_congr hcf]
    _ = (P.map (fun ω ik => Pk (Equiv.prodCongr σ (Equiv.refl (Fin 3)) ik) ω)).map Θ := by
        rw [Measure.map_map hρι (hΘ.comp hPvec), Measure.map_map hΘ
          (measurable_pi_iff.2 fun ik => hPm _)]
        rfl
    _ = (P.map Pvec).map Θ := by rw [hperm]
    _ = P.map (fun ω => coeFun (Wc ω)) := by
        rw [Measure.map_map hΘ hPvec, Measure.map_congr hcf]
    _ = (P.map Wc).map coeFun := by
        rw [Measure.map_map measurable_coeFun hWc]
        rfl

theorem map_init_perm (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (σ : Equiv.Perm (Fin N)) :
    (P.map fun ω => (X₀ ω, V₀ ω)).map
        (fun a => ((fun j => a.1 (σ j)), (fun j => a.2 (σ j)))) =
      P.map fun ω => (X₀ ω, V₀ ω) := by
  set Z : Fin N → Ω → Phase := fun i ω => phase (X₀ ω i) (V₀ ω i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp hL.1)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp hL.1)))
  have hid : ∀ i j, P.map (Z i) = P.map (Z j) := fun i j =>
    (hL.2.2.2.2.1 i).map_eq.trans (hL.2.2.2.2.1 j).map_eq.symm
  have hperm := map_perm_of_iIndepFun (fun i => (hZm i).aemeasurable) hL.2.2.2.2.2.1 hid σ
  set Zvec : Ω → (Fin N → Phase) := fun ω i => Z i ω with hZvec
  set Ξ : (Fin N → Phase) → Cfg N × Cfg N :=
    fun p => ((fun i => (WithLp.ofLp (p i)).1), (fun i => (WithLp.ofLp (p i)).2)) with hΞ
  have hΞm : Measurable Ξ := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun i => ?_)
    · exact measurable_fst.comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i))
    · exact measurable_snd.comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i))
  have hZvm : Measurable Zvec := measurable_pi_iff.2 hZm
  have hA : (fun ω => (X₀ ω, V₀ ω)) = Ξ ∘ Zvec := by
    funext ω; simp [hΞ, hZvec, hZ, phase]
  have hperA : ∀ ω, ((fun j => X₀ ω (σ j)), (fun j => V₀ ω (σ j))) = Ξ (fun i => Z (σ i) ω) := by
    intro ω; simp [hΞ, hZ, phase]
  have hpm : Measurable fun a : Cfg N × Cfg N => ((fun j => a.1 (σ j)), (fun j => a.2 (σ j))) :=
    ((measurable_perm_pi σ).comp measurable_fst).prodMk ((measurable_perm_pi σ).comp measurable_snd)
  calc (P.map fun ω => (X₀ ω, V₀ ω)).map
        (fun a => ((fun j => a.1 (σ j)), (fun j => a.2 (σ j))))
      = P.map (fun ω => ((fun j => X₀ ω (σ j)), (fun j => V₀ ω (σ j)))) := by
        rw [Measure.map_map hpm (hL.1.mono le_rfl le_rfl)]
        rfl
    _ = P.map (Ξ ∘ fun ω i => Z (σ i) ω) := by
        congr 1
    _ = (P.map (fun ω i => Z (σ i) ω)).map Ξ := by
        rw [Measure.map_map hΞm (measurable_pi_iff.2 fun i => hZm _)]
    _ = (P.map Zvec).map Ξ := by rw [hperm]
    _ = P.map fun ω => (X₀ ω, V₀ ω) := by rw [Measure.map_map hΞm hZvm, ← hA]

/-- **Law invariance of the launch** under relabelling of the particles (the exchangeability of the
standard launch): the initial sample is i.i.d., the noise is a family of i.i.d. (coordinatewise)
Brownian motions, and the two are independent. -/
theorem map_launch_perm (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {Wc : Ω → C(ℝ≥0, Cfg N)}
    (hWc : Measurable Wc) (hae : ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω) (σ : Equiv.Perm (Fin N)) :
    (P.map fun ω => ((X₀ ω, V₀ ω, Wc ω) : LData N)).map (permLData σ) =
      P.map fun ω => ((X₀ ω, V₀ ω, Wc ω) : LData N) := by
  set A : Ω → Cfg N × Cfg N := fun ω => (X₀ ω, V₀ ω) with hAdef
  have hAm : Measurable A := hL.1
  have hflip : Measurable fun (u : Fin N → ℝ≥0 → Space) (t : ℝ≥0) (i : Fin N) => u i t :=
    measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply t).comp (measurable_pi_apply i)
  have h1 : IndepFun A (fun ω => (fun (t : ℝ≥0) (i : Fin N) => W i t ω)) P :=
    hL.2.2.2.2.2.2.comp measurable_id hflip
  have h2 : IndepFun A (fun ω => coeFun (Wc ω)) P :=
    h1.congr (ae_eq_refl _) (by
      filter_upwards [hae] with ω h
      funext t i
      exact (h t i).symm)
  have h3 : IndepFun A Wc P := indepFun_of_coeFun h2
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hWc.aemeasurable).1 h3
  set permA : Cfg N × Cfg N → Cfg N × Cfg N :=
    fun a => ((fun j => a.1 (σ j)), (fun j => a.2 (σ j))) with hpermA
  have hpermAm : Measurable permA :=
    ((measurable_perm_pi σ).comp measurable_fst).prodMk ((measurable_perm_pi σ).comp measurable_snd)
  have hA' : (P.map A).map permA = P.map A := map_init_perm hL σ
  have hW' : (P.map Wc).map (permPath σ) = P.map Wc := map_noise_perm hL hWc hae σ
  have hpair : Measurable fun ω => (A ω, Wc ω) := hAm.prodMk hWc
  have hℓ : (fun ω => ((X₀ ω, V₀ ω, Wc ω) : LData N)) =
      (MeasurableEquiv.prodAssoc : (Cfg N × Cfg N) × C(ℝ≥0, Cfg N) ≃ᵐ _) ∘ fun ω => (A ω, Wc ω) :=
    rfl
  have hpe : permLData σ ∘ (MeasurableEquiv.prodAssoc : (Cfg N × Cfg N) × C(ℝ≥0, Cfg N) ≃ᵐ _) =
      (MeasurableEquiv.prodAssoc : (Cfg N × Cfg N) × C(ℝ≥0, Cfg N) ≃ᵐ _) ∘
        Prod.map permA (permPath σ) := rfl
  have hmap : (P.map fun ω => (A ω, Wc ω)).map (Prod.map permA (permPath σ)) =
      P.map fun ω => (A ω, Wc ω) := by
    rw [hprod, ← Measure.map_prod_map _ _ hpermAm (measurable_permPath σ), hA', hW']
  rw [hℓ, ← Measure.map_map (MeasurableEquiv.prodAssoc.measurable) hpair,
    Measure.map_map (measurable_permLData σ) (MeasurableEquiv.prodAssoc.measurable), hpe,
    ← Measure.map_map (MeasurableEquiv.prodAssoc.measurable)
      (hpermAm.prodMap (measurable_permPath σ)), hmap]

end Law

section Tagged

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- The phase path of particle `k` on `[0,T]` read off solution paths. -/
def pathOf (T : ℝ) (z : SPath N) (k : Fin N) : PathSpace T :=
  ⟨fun s => phase (z.1 (s : ℝ).toNNReal k) (z.2 (s : ℝ).toNNReal k), by
    have hx : Continuous fun t : ℝ≥0 => z.1 t k := (continuous_apply k).comp z.1.continuous
    have hv : Continuous fun t : ℝ≥0 => z.2 t k := (continuous_apply k).comp z.2.continuous
    unfold phase
    fun_prop⟩

theorem measurable_pathOf (T : ℝ) (k : Fin N) : Measurable fun z : SPath N => pathOf T z k := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  exact (WithLp.measurable_toLp 2 (Space × Space)).comp
    ((measurable_path_coord k _).comp measurable_fst |>.prodMk
      ((measurable_path_coord k _).comp measurable_snd))

omit [IsProbabilityMeasure P] in
theorem pathOf_perm (T : ℝ) (σ : Equiv.Perm (Fin N)) (z : SPath N) (j : Fin N) :
    pathOf T (permSPath σ z) j = pathOf T z (σ j) := rfl

omit [MeasurableSpace Ω] in
theorem particlePath_eq_pathOf (T : ℝ) {X V : ℝ≥0 → Ω → Fin N → Space}
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) (ω : Ω)
    (k : Fin N) : particlePath T X V h ω k = pathOf T (solPath h ω) k := rfl

/-- **Exchangeability of the tagged errors.** For a standard launch and *any* global
collision-free solution, the tagged squared error of particle `i` has the same expectation as that
of particle `j`, for every measurable reference map `Φ'`.  (Law determination: the pair
(launch, solution) has a relabelling-invariant law, since the solution relation is a Borel set with
functional fibres, Lusin–Souslin, and the launch law is invariant.) -/
theorem lintegral_tagged_error_eq (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ}
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    {T : ℝ} {Φ' : Phase → PathSpace T} (hΦ : Measurable Φ') (i j : Fin N) :
    ∫⁻ ω, edist (particlePath T X V hS.2.1 ω i) (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P =
      ∫⁻ ω, edist (particlePath T X V hS.2.1 ω j) (Φ' (phase (X₀ ω j) (V₀ ω j))) ^ 2 ∂P := by
  obtain ⟨Wc, hWc, hae⟩ := exists_noiseModification hL
  set ℓ : Ω → LData N := fun ω => (X₀ ω, V₀ ω, Wc ω) with hℓ
  have hℓm : Measurable ℓ := hL.1.fst.prodMk (hL.1.snd.prodMk hWc)
  have hSm := measurable_solPath hL hS
  have hpair : Measurable fun ω => (ℓ ω, solPath hS.2.1 ω) := hℓm.prodMk hSm
  set Λ : Measure (LData N × SPath N) := P.map fun ω => (ℓ ω, solPath hS.2.1 ω) with hΛ
  set σ : Equiv.Perm (Fin N) := Equiv.swap i j with hσ
  set perm : LData N × SPath N → LData N × SPath N :=
    fun p => (permLData σ p.1, permSPath σ p.2) with hperm
  have hpermm : Measurable perm :=
    ((measurable_permLData σ).comp measurable_fst).prodMk
      ((measurable_permSPath σ).comp measurable_snd)
  have hR := measurableSet_solRel (N := N) ν
  have hmem := ae_mem_solRel hS hae
  have hΛR : Λ (SolRel N ν)ᶜ = 0 := by
    rw [hΛ, Measure.map_apply hpair hR.compl]
    exact ae_iff.1 hmem
  have hΛ'R : (Λ.map perm) (SolRel N ν)ᶜ = 0 := by
    rw [Measure.map_apply hpermm hR.compl]
    refine measure_mono_null ?_ hΛR
    intro p hp hpR
    exact hp (solRel_perm σ hpR)
  have hL1 : Λ.map Prod.fst = P.map ℓ := by
    rw [hΛ, Measure.map_map measurable_fst hpair]
    rfl
  have hmarg : (Λ.map perm).map Prod.fst = Λ.map Prod.fst := by
    rw [Measure.map_map measurable_fst hpermm]
    have e : (Prod.fst ∘ perm) = permLData σ ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_permLData σ) measurable_fst, hL1]
    exact map_launch_perm hL hWc hae σ
  have hinj : ∀ p ∈ SolRel N ν, ∀ q ∈ SolRel N ν, p.1 = q.1 → p = q := by
    rintro ⟨d, z⟩ hp ⟨d', z'⟩ hq h
    simp only at h
    subst h
    exact Prod.ext rfl (solRel_functional hp hq)
  have hSB1 : StandardBorelSpace (LData N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
  have hSB2 : StandardBorelSpace (SPath N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance
  have hΛeq : Λ.map perm = Λ := measure_eq_of_functional hR hinj hΛ'R hΛR hmarg
  set H : Fin N → LData N × SPath N → ℝ≥0∞ := fun k p =>
    edist (pathOf T p.2 k) (Φ' (phase (p.1.1 k) (p.1.2.1 k))) ^ 2 with hH
  have hHm : ∀ k, Measurable (H k) := fun k => by
    have h1 : Measurable fun p : LData N × SPath N => phase (p.1.1 k) (p.1.2.1 k) :=
      (WithLp.measurable_toLp 2 (Space × Space)).comp
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact (measurable_edist.comp (((measurable_pathOf T k).comp measurable_snd).prodMk
      (hΦ.comp h1))).pow_const 2
  have hHperm : ∀ p, H j (perm p) = H i p := fun p => by
    have e1 : pathOf T (permSPath σ p.2) j = pathOf T p.2 i := by
      rw [pathOf_perm, hσ, Equiv.swap_apply_right]
    show edist (pathOf T (permSPath σ p.2) j)
      (Φ' (phase (p.1.1 (σ j)) (p.1.2.1 (σ j)))) ^ 2 = _
    rw [e1, hσ, Equiv.swap_apply_right]
  calc ∫⁻ ω, edist (particlePath T X V hS.2.1 ω i) (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P
      = ∫⁻ ω, H i (ℓ ω, solPath hS.2.1 ω) ∂P := rfl
    _ = ∫⁻ p, H i p ∂Λ := (lintegral_map (hHm i) hpair).symm
    _ = ∫⁻ p, H j (perm p) ∂Λ := by simp only [hHperm]
    _ = ∫⁻ p, H j p ∂(Λ.map perm) := (lintegral_map (hHm j) hpermm).symm
    _ = ∫⁻ p, H j p ∂Λ := by rw [hΛeq]
    _ = ∫⁻ ω, H j (ℓ ω, solPath hS.2.1 ω) ∂P := lintegral_map (hHm j) hpair

end Tagged

end TerminalFieldCoulomb.Recovery
