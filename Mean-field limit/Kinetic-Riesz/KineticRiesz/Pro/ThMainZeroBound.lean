module

public import KineticRiesz.Pro.ThMainZeroTV
public import KineticRiesz.Pro.ThMainReduction
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClass
variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneA.ThClassStab
variable {h0 : 2*0 ≤ d}
variable {Y : ℝ → Config d N → Config d N} {S : Set (Config d N)}
  {acc : ℝ → Config d N → Fin N → Pos d} {K : Set (Pos d)}
  {δ Csp : ℝ} {sd : Fin N → Fin 0 → ℕ} {m₀ : ℕ}

theorem survivor_bound (hs : 0 ≤ s) (hT : 0 < T) (hf : IsProbDensity f)
    (hfm : Measurable f) (hΦ : IsRieszCharSol s f T Φ)
    (hB : ∀ t : Icc (0:ℝ) T, ∀ z, f z ≠ 0 → ‖Φ t z‖ ≤ R)
    (hsu : survivors s h0 lam A A' A'' K δ T Csp N m₀ sd Y S acc)
    (hS : MeasurableSet S)
    (hY : Measurable (fun p : Config d N × ℝ => Y p.2 p.1))
    {P : Measure (Config d N)} {a : ℝ≥0∞}
    (hdom : ∀ t : Icc (0:ℝ) T, (P.restrict S).map (Y t) ≤
      a • Measure.pi (fun _ : Fin N => pushDensity f Φ t)) :
    ∀ᵐ Z ∂P, Z ∈ S → ∀ (t : Icc (0:ℝ) T) i, ‖particlePath (odeField s 1) T Z t i‖ ≤ R := by
  have hne : ∀ᵐ z ∂(densMeas f), f z ≠ 0 := by
    rw [densMeas, ae_withDensity_iff hfm.ennreal_ofReal]
    exact ae_of_all _ fun z hz h => hz (by rw [h]; simp)
  have hb (t : Icc (0:ℝ) T) : ∀ᵐ z ∂(pushDensity f Φ t), ‖z‖ ≤ R := by
    have hm : Measurable (Φ t) :=
      (hΦ.flow_continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨t.property, mem_univ z⟩)).measurable
    rw [pushDensity,ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    exact hne.mono (hB t)

  have hy (t : Icc (0:ℝ) T) : ∀ᵐ Z ∂P.restrict S, ∀ i, ‖Y t Z i‖ ≤ R := by
    have := push_prob hf hΦ.flow_continuous t
    have hm : Measurable (Y t) := hY.comp (show Measurable (fun x : Config d N => (x,(t:ℝ))) by fun_prop)
    apply ae_of_ae_map hm.aemeasurable (p:=fun Z => ∀ i, ‖Z i‖ ≤ R)
    apply (restore_ac_of_le_smul (hdom t)).ae_le
    change ∀ᵐ Z ∂(Measure.pi (fun _ : Fin N => pushDensity f Φ t)), ∀ i, ‖Z i‖ ≤ R
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : Fin N => pushDensity f Φ t) i).quasiMeasurePreserving.ae (hb t)
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  rw [← ae_restrict_iff' hS]
  filter_upwards [ae_all_iff.mpr (fun n => hy (TopologicalSpace.denseSeq (Icc (0:ℝ) T) n)),ae_restrict_mem hS]
    with Z hY' hz
  intro t i
  have hc : IsClosed {u : Icc (0:ℝ) T | ‖particlePath (odeField s 1) T Z u i‖ ≤ R} :=
    isClosed_le ((continuous_apply i).comp (continuous_particlePath _ _ Z)).norm continuous_const
  refine closure_minimal ?_ hc (TopologicalSpace.denseRange_denseSeq (Icc (0:ℝ) T) t)
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq,survivor_path hs hsu hz]
  exact hY' n i

#print axioms survivor_bound

theorem bounded_discrepancy (hN : 0 < N) (hR : 0 < R) {ε : ℝ}
    {Z : Config d N} (t : Icc (0:ℝ) T)
    (hP : ∀ i, ‖particlePath (odeField s 1) T Z t i‖ ≤ R)
    (hΦ : ∀ i, ‖Φ t (Z i)‖ ≤ R)
    (h : avgPath s T Φ Z < ENNReal.ofReal ε) :
    discrepancy s T Φ Z t ≤ 4*R*ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sep_le_avg hN h t) (by positivity : 0 ≤ 4*R))
  unfold discrepancy sep
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let x := particlePath (odeField s 1) T Z t i
  let y := Φ t (Z i)
  change ‖x.1-y.1‖^2 + ‖x.2-y.2‖^2 ≤ 4*R*‖x-y‖
  have hx : ‖x-y‖ ≤ 2*R := (norm_sub_le x y).trans ((add_le_add (hP i) (hΦ i)).trans (by linarith))
  have h1 : ‖x.1-y.1‖ ≤ ‖x-y‖ := norm_fst_le (x-y)
  have h2 : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,pow_le_pow_left₀ (norm_nonneg _) h2 2,
    mul_le_mul_of_nonneg_right hx (norm_nonneg (x-y))]

#print axioms bounded_discrepancy

theorem track_supported (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ R : ℝ, (∀ t : Icc (0:ℝ) T, ∀ z, f z ≠ 0 → ‖Φ t z‖ ≤ R) →
      ∀ᶠ N in atTop, ∃ S : Set (Config d N), MeasurableSet S ∧ prodLaw f N Sᶜ ≤ r N ∧
        ∀ᵐ Z ∂prodLaw f N, Z ∈ S → ∀ (t : Icc (0:ℝ) T) i,
          ‖particlePath (odeField s 1) T Z t i‖ ≤ R)
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => prodLaw f N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0)) :
    Tracking (fun N => N) (fun _ => odeField s 1) T (prodLaw f) (fun t => Φ t) := by
  have := restore_densMeas_isProb hf
  have hπ (N : ℕ) : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hnc (N : ℕ) : ∀ᵐ Z ∂prodLaw f N, NoCollision Z :=
    restoring_noCollision hd hf zero_lt_one (densMeas f) (by simp) N
  have he := (iid_energy hd hs0 hs hf hfc hfs).2
  obtain ⟨R,hR,hR0,hRK,_⟩ := slab_compact hfs hΦ
  obtain ⟨A,C,hA,hbd⟩ := track_bound hd hs0 hs hf hT hΦ
  let E := vlasovEnergy s f
  let D := A*(E + 2*R)+C
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_

  have hsmall : Tendsto (fun δ : ℝ => ENNReal.ofReal (4*R*δ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun δ : ℝ => 4*R*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul (4*R))
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hsmall.eventually_lt_const hε)).exists
  have hbad := hr.add (ha _ (ENNReal.ofReal_pos.mpr hδ))
  have ht := ((ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal A) he (Or.inr ENNReal.ofReal_ne_top)).add
    (tendsto_const_nhds (x:=ENNReal.ofReal (4*R*δ)))).add
    (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal D) hbad (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero,zero_add,add_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const hδ',hb R hRK] with n hn hn' hb'
  obtain ⟨S,hS,hS',hY⟩ := hb'
  let U := {Z : Config d n | ENNReal.ofReal δ ≤ avgPath s T Φ Z}
  have hU : MeasurableSet U := measurableSet_le measurable_const (measurable_avgError hs0 hΦ)

  have hu : prodLaw f n (Sᶜ ∪ U) ≤ r n + prodLaw f n U :=
    (measure_union_le _ _).trans (add_le_add hS' le_rfl)
  refine le_trans ?_ hn'.le
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hu (ENNReal.ofReal D)))
  refine track_ineq hA (hS.compl.union hU) ?_
  obtain ⟨i,hi'⟩ := first_label (u:=fun _ => f) (fun _ => hf) (init_iid hf).1 n hn
  filter_upwards [hnc n, support_all (prod_symm n hf) i hi' hfc.measurable,hY] with Z hZ hpos hy
  intro t
  by_cases hbad : Z ∈ Sᶜ ∪ U
  · rw [indicator_of_mem hbad]
    refine (hbd n hn Z hZ t).trans ?_
    have hp := compact_energy hs0 hR (Z:=Z) (fun i => hR0 _ (hpos i)) E
    have hh := mul_le_mul_of_nonneg_left hp hA
    change A * modEnergy s Z + C ≤ A * |particleEnergy s Z - E| + 4*R*δ + D
    unfold D
    linarith only [hh,show 0 ≤ 4*R*δ by positivity]
  rw [indicator_of_notMem hbad,add_zero]
  refine (bounded_discrepancy hn hR t (hy (of_not_not fun h => hbad (.inl h)) t)
    (fun i => hRK t _ (hpos i)) (lt_of_not_ge fun h => hbad (.inr h))).trans ?_
  exact le_add_of_nonneg_left (mul_nonneg hA (abs_nonneg _))

#print axioms track_supported
