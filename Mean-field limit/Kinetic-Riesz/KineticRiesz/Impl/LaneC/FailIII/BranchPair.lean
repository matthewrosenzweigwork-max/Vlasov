module

public import KineticRiesz.Impl.LaneC.FailIII.SecCpMore
public import KineticRiesz.Impl.LaneC.FailIII.SplitSepAE
public import KineticRiesz.Impl.LaneC.FailIII.IncomingVel
public import KineticRiesz.Impl.LaneC.FailIII.Lift
public import KineticRiesz.LaneG.FailureE1

/-!
# th:failure (iii), node Fiii5 (5e, pairs, both branches): the conditioned endpoint event of one selection

FIII5E_DESIGN E3 + Fubini. For an injective selection `g` of `q` groups, members `a`, and a measurable
target `T` for the `-h` endpoints of the selected members, the group law conditioned on the separation of
the unselected centres gives the event `{allowed ∧ endpoints ∈ T}` at most
`∫⁻ θs, Z_j⁻ᵠ (1+ε)^q m ∫⁻_T ∏_l r_C(‖y_l.1‖) r_P(‖y_l.2 - pairSgn(a_l) k_l.1 n₋(k_l)‖) dθ^q(θs)`,
with `k_l = phaseParam` of the internal phase `θs_l` (IncomingVel). Generic in the internal law `θ N`
(a probability law carried by pair orbits with parameters in the compact `K`); `m = 2` is a binder so
that the consumer can instantiate `m := grpSize d`.
Ingredients (staged): `cond_sepOff_le_lintegral` (SplitSepAE), `section_cp_le_pair` (SecCp),
`ae_cpLaw_ball` (Lift), `phaseParam_eq` (IncomingVel), G's `measurableSet_allowed_fst`,
`measurable_grpConfig_zero` (FailureE1), `measurable_exactFlowAt` (FailEntLower), `groupOrbitOf_zero`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory ProbabilityTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Coordinatewise almost-everywhere statements lift to the finite product. -/
theorem ae_pi_forall {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ r ∂(Measure.pi fun _ : ι => μ), ∀ i, p (r i) :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i)).eventually hp

/-- Fiii5 (5e, pairs, `-h` branch). -/
theorem branch_pair_minus {m : ℕ} (hm : m = 2) (hd : 2 ≤ d) {s : ℝ}
    (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k)
    {mm : ℝ≥0} (hmm : 1 < mm) (q j : ℕ) {ε : ℝ} (hε : 0 < ε) (θ : ℕ → Measure (Config d m))
    [hθp : ∀ N, IsProbabilityMeasure (θ N)]
    (hθ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ X ∂(θ N), ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg hm X) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Fin q → Fin n) (_hg : Function.Injective g) (a : Fin q → Fin 2)
      (T : Set (Fin q → Pos d × Pos d)), MeasurableSet T →
      ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (θ (m * n)))[|
          sepOff (fun x : (Pos d × Pos d) × Config d m => x.1.1) (8 * sepB δ.D (m * n))
            (fun i => ∃ l, g l = i)])
        {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
          (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (-stepH δ.H (m * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
              (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (ω i).2) 0)
              (secIdx g (fun l => Fin.cast hm.symm (a l)) l)) ∈ T} ≤
        ∫⁻ θs, ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          (ENNReal.ofReal (1 + ε) ^ q * (mm : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos d × Pos d in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - pairSgn (a l) • ((phaseParam s lam (m * n) (castCfg hm (θs l))).1 •
                pairNMinus s (phaseParam s lam (m * n) (castCfg hm (θs l))))‖))
          ∂(Measure.pi fun _ : Fin q => θ (m * n)) := by
  subst hm
  simp only [castCfg_rfl, Fin.cast_eq_self]
  have hs0 : 0 ≤ s := by rcases hs' with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs'.imp id And.left
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  filter_upwards [section_cp_le_pair hd hs' hδ hlam hK hKdom hmm q j hε (Θ := ℕ × Config d 2) Prod.snd
      (fun p => phaseParam s lam p.1 p.2), eventually_gt_atTop 0] with n hn hn0
  intro g hg a T hT
  set h := stepH δ.H (2 * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) : Config d (2 * n) → Config d (2 * n)) :=
    measurable_exactFlowAt hs' hlam hh ⟨le_rfl, by linarith⟩
  have hG : Measurable (fun ω : Fin n → (Pos d × Pos d) × Config d 2 =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
        (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) :=
    measurable_grpConfig_zero (fun X => groupOrbitOf s (lam / (2 * n : ℕ)) X)
      (fun X => groupOrbitOf_zero _ _ X)
  set Bs : Set (Fin n → (Pos d × Pos d) × Config d 2) :=
    {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-h) h (-h) (grpConfig (fun i => (ω i).1.1)
        (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) ∈ T}
    with hBsdef
  have hBm : MeasurableSet Bs := by
    have hf : Measurable (fun ω : Fin n → (Pos d × Pos d) × Config d 2 => fun l =>
        exactFlowAt (odeField s lam) (-h) h (-h) (grpConfig (fun i => (ω i).1.1)
          (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) :=
      Measurable.of_eval fun l => (measurable_pi_apply _).comp (hEm.comp hG)
    exact (measurableSet_allowed_fst (Θ := Config d 2) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n).inter
      (hf hT)
  have hSm : MeasurableSet (sepOff (fun x : (Pos d × Pos d) × Config d 2 => x.1.1) (8 * sepB δ.D (2 * n))
      (fun i => ∃ l, g l = i)) :=
    measurableSet_sepOff (measurable_fst.comp measurable_fst) _ _
  refine cond_sepOff_le_lintegral (cpLaw δ j) (θ (2 * n)) (fun x => x.1.1) _ _ (selEquiv g hg) hBm hSm ?_
  -- the good set of one group: velocity in the level-`j` ball, phase on a pair orbit with parameter in `K`
  have hN : 1 ≤ 2 * n := by omega
  have hgood : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP ∧
      ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = x.2 := by
    have h1 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_cpLaw_ball δ j).mono fun x hx => hx.2)
    have h2 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = x.2 :=
      Measure.quasiMeasurePreserving_snd.ae ((hθ (2 * n) hN).mono fun X hX => by
        simpa only [castCfg_rfl] using hX)
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  have hkf : ∀ X : Config d 2, (∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X) →
      phaseParam s lam (2 * n) X ∈ K ∧
        ∃ w, IsPairOrbit s lam (2 * n) (phaseParam s lam (2 * n) X) w ∧ w 0 = X := by
    rintro X ⟨k, hk, w, hw, rfl⟩
    rw [phaseParam_eq hs0 hlam (by omega) (hKdom k hk) hw]
    exact ⟨hk, w, hw, rfl⟩
  filter_upwards [ae_pi_forall _ hgood] with r hr
  filter_upwards [ae_pi_forall _ ((hθ (2 * n) hN).mono fun X hX => by simpa only [castCfg_rfl] using hX)]
    with θs hθs
  -- transport to `Θ' = ℕ × Config d 2` (the orbit level `2n` carried along), where `kf` is fixed
  set Bs' : Set (Fin n → (Pos d × Pos d) × (ℕ × Config d 2)) :=
    {ω | (fun i => ((ω i).1, (ω i).2.2)) ∈ Bs} with hBs'def
  have hBm' : MeasurableSet Bs' :=
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).fst).prodMk ((measurable_pi_apply i).snd.snd)) hBm
  have hev : ∀ ω ∈ Bs', IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
        (-stepH δ.H (2 * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
          (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2.2) 0) (secIdx g a l)) ∈ T :=
    fun ω hω => hω
  have key := hn g hg a T hT Bs' hBm' hev (fun i => ((r i).1, (2 * n, (r i).2))) (fun l => (2 * n, θs l))
    (fun i => (hr i).1) (fun i => hkf _ (hr i).2) (fun l => hkf _ (hθs l))
  refine le_of_eq_of_le ?_ key
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, hBs'def]
  have hfill : (fun i => (((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos d × Pos d) × (ℕ × Config d 2)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × (ℕ × Config d 2))
          (selEquiv g hg) (fun l => (z l, (2 * n, θs l))), fun i => ((r i).1, (2 * n, (r i).2))) i).1,
        ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos d × Pos d) × (ℕ × Config d 2)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × (ℕ × Config d 2))
          (selEquiv g hg) (fun l => (z l, (2 * n, θs l))), fun i => ((r i).1, (2 * n, (r i).2))) i).2.2)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => (Pos d × Pos d) × Config d 2)
        (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × Config d 2)
          (selEquiv g hg) (fun l => (z l, θs l)), r) := by
    funext i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [fill_apply_g g hg _ _ l, fill_apply_g g hg _ _ l]
    · rw [fill_apply_not g hg _ _ hi, fill_apply_not g hg _ _ hi]
  rw [hfill]

/-- Fiii5 (5e, pairs, `+h` branch; the `S`-image is taken by the consumer through `T`). -/
theorem branch_pair_plus {m : ℕ} (hm : m = 2) (hd : 2 ≤ d) {s : ℝ}
    (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k)
    {mm : ℝ≥0} (hmm : 1 < mm) (q j : ℕ) {ε : ℝ} (hε : 0 < ε) (θ : ℕ → Measure (Config d m))
    [hθp : ∀ N, IsProbabilityMeasure (θ N)]
    (hθ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ X ∂(θ N), ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg hm X) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Fin q → Fin n) (_hg : Function.Injective g) (a : Fin q → Fin 2)
      (T : Set (Fin q → Pos d × Pos d)), MeasurableSet T →
      ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (θ (m * n)))[|
          sepOff (fun x : (Pos d × Pos d) × Config d m => x.1.1) (8 * sepB δ.D (m * n))
            (fun i => ∃ l, g l = i)])
        {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
          (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (stepH δ.H (m * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
              (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (ω i).2) 0)
              (secIdx g (fun l => Fin.cast hm.symm (a l)) l)) ∈ T} ≤
        ∫⁻ θs, ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          (ENNReal.ofReal (1 + ε) ^ q * (mm : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos d × Pos d in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - pairSgn (a l) • ((phaseParam s lam (m * n) (castCfg hm (θs l))).1 •
                pairNPlus s (phaseParam s lam (m * n) (castCfg hm (θs l))))‖))
          ∂(Measure.pi fun _ : Fin q => θ (m * n)) := by
  subst hm
  simp only [castCfg_rfl, Fin.cast_eq_self]
  have hs0 : 0 ≤ s := by rcases hs' with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs'.imp id And.left
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  filter_upwards [section_cp_le_pair_plus hd hs' hδ hlam hK hKdom hmm q j hε (Θ := ℕ × Config d 2) Prod.snd
      (fun p => phaseParam s lam p.1 p.2), eventually_gt_atTop 0] with n hn hn0
  intro g hg a T hT
  set h := stepH δ.H (2 * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm : Measurable (exactFlowAt (odeField s lam) (-h) h h : Config d (2 * n) → Config d (2 * n)) :=
    measurable_exactFlowAt hs' hlam hh ⟨by linarith, le_rfl⟩
  have hG : Measurable (fun ω : Fin n → (Pos d × Pos d) × Config d 2 =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
        (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) :=
    measurable_grpConfig_zero (fun X => groupOrbitOf s (lam / (2 * n : ℕ)) X)
      (fun X => groupOrbitOf_zero _ _ X)
  set Bs : Set (Fin n → (Pos d × Pos d) × Config d 2) :=
    {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-h) h h (grpConfig (fun i => (ω i).1.1)
        (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) ∈ T}
    with hBsdef
  have hBm : MeasurableSet Bs := by
    have hf : Measurable (fun ω : Fin n → (Pos d × Pos d) × Config d 2 => fun l =>
        exactFlowAt (odeField s lam) (-h) h h (grpConfig (fun i => (ω i).1.1)
          (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) :=
      Measurable.of_eval fun l => (measurable_pi_apply _).comp (hEm.comp hG)
    exact (measurableSet_allowed_fst (Θ := Config d 2) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n).inter
      (hf hT)
  have hSm : MeasurableSet (sepOff (fun x : (Pos d × Pos d) × Config d 2 => x.1.1) (8 * sepB δ.D (2 * n))
      (fun i => ∃ l, g l = i)) :=
    measurableSet_sepOff (measurable_fst.comp measurable_fst) _ _
  refine cond_sepOff_le_lintegral (cpLaw δ j) (θ (2 * n)) (fun x => x.1.1) _ _ (selEquiv g hg) hBm hSm ?_
  -- the good set of one group: velocity in the level-`j` ball, phase on a pair orbit with parameter in `K`
  have hN : 1 ≤ 2 * n := by omega
  have hgood : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP ∧
      ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = x.2 := by
    have h1 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_cpLaw_ball δ j).mono fun x hx => hx.2)
    have h2 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (2 * n))), ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = x.2 :=
      Measure.quasiMeasurePreserving_snd.ae ((hθ (2 * n) hN).mono fun X hX => by
        simpa only [castCfg_rfl] using hX)
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  have hkf : ∀ X : Config d 2, (∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X) →
      phaseParam s lam (2 * n) X ∈ K ∧
        ∃ w, IsPairOrbit s lam (2 * n) (phaseParam s lam (2 * n) X) w ∧ w 0 = X := by
    rintro X ⟨k, hk, w, hw, rfl⟩
    rw [phaseParam_eq hs0 hlam (by omega) (hKdom k hk) hw]
    exact ⟨hk, w, hw, rfl⟩
  filter_upwards [ae_pi_forall _ hgood] with r hr
  filter_upwards [ae_pi_forall _ ((hθ (2 * n) hN).mono fun X hX => by simpa only [castCfg_rfl] using hX)]
    with θs hθs
  -- transport to `Θ' = ℕ × Config d 2` (the orbit level `2n` carried along), where `kf` is fixed
  set Bs' : Set (Fin n → (Pos d × Pos d) × (ℕ × Config d 2)) :=
    {ω | (fun i => ((ω i).1, (ω i).2.2)) ∈ Bs} with hBs'def
  have hBm' : MeasurableSet Bs' :=
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).fst).prodMk ((measurable_pi_apply i).snd.snd)) hBm
  have hev : ∀ ω ∈ Bs', IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
        (stepH δ.H (2 * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
          (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (ω i).2.2) 0) (secIdx g a l)) ∈ T :=
    fun ω hω => hω
  have key := hn g hg a T hT Bs' hBm' hev (fun i => ((r i).1, (2 * n, (r i).2))) (fun l => (2 * n, θs l))
    (fun i => (hr i).1) (fun i => hkf _ (hr i).2) (fun l => hkf _ (hθs l))
  refine le_of_eq_of_le ?_ key
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, hBs'def]
  have hfill : (fun i => (((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos d × Pos d) × (ℕ × Config d 2)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × (ℕ × Config d 2))
          (selEquiv g hg) (fun l => (z l, (2 * n, θs l))), fun i => ((r i).1, (2 * n, (r i).2))) i).1,
        ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos d × Pos d) × (ℕ × Config d 2)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × (ℕ × Config d 2))
          (selEquiv g hg) (fun l => (z l, (2 * n, θs l))), fun i => ((r i).1, (2 * n, (r i).2))) i).2.2)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => (Pos d × Pos d) × Config d 2)
        (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × Config d 2)
          (selEquiv g hg) (fun l => (z l, θs l)), r) := by
    funext i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [fill_apply_g g hg _ _ l, fill_apply_g g hg _ _ l]
    · rw [fill_apply_not g hg _ _ hi, fill_apply_not g hg _ _ hi]
  rw [hfill]

end KineticRiesz.Impl.LaneC.FailIII
