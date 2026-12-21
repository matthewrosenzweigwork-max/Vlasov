module
public import KineticRiesz.Pro.CorEqualAlongLabels
public import KineticRiesz.Pro.ThMainPlan
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}


def deviations_along (s : ℝ) (u : Phase d → ℝ) (T : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s u T Φ)
    (P : (n : ℕ) → Config d (I n) → ℝ) (k n : ℕ) : ℝ≥0∞ :=
  let A := configMeas (P n)
  error s (vlasovEnergy s u) A +
    (ENNReal.ofReal (risk s (charPathOf hΦ.flow_continuous) A) +
    (track s T Φ A + KLerr u A (k+1)))

theorem deviations_limit_along {u : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {hΦ : IsRieszCharSol s u T Φ} {P : (n : ℕ) → Config d (I n) → ℝ}
    (h : CommonRow (I:=I) s u T hΦ P) (k : ℕ) :
    Tendsto (deviations_along s u T hΦ P k) atTop (𝓝 0) := by
  obtain ⟨_,hi,he,hr,ht⟩ := h
  have hh := he.add ((ENNReal.tendsto_ofReal hr).add (ht.add (kl_along_limit hi (k:=k+1) (by omega))))
  simpa only [deviations_along,ENNReal.ofReal_zero,add_zero] using! hh

theorem decompose_along {u : ℕ → Phase d → ℝ} {S : ℕ → ℝ}
    {φ : ℕ → ℝ → Phase d → Phase d} {hφ : ∀ j, IsRieszCharSol s (u j) (S j) (φ j)}
    {Q : (j n : ℕ) → Config d (I n) → ℝ} {m : ℕ → ℕ}
    (hd : ∀ k, Tendsto (fun n => deviations_along s (u (m n)) (S (m n)) (hφ (m n)) (Q (m n)) k n)
      atTop (𝓝 0)) :
    let P := fun n => configMeas (Q (m n) n)
    Tendsto (fun n => error s (vlasovEnergy s (u (m n))) (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk s (charPathOf (hφ (m n)).flow_continuous) (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => track s (S (m n)) (φ (m n)) (P n)) atTop (𝓝 0) ∧
    (∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hkn : k ≤ I n,
      klDiv (margLE k hkn (P n)) (prodLaw (u (m n)) k) ≤ ε) := by
  simp only [deviations_along] at hd
  have a k := limit_parts (hd k)
  have b k := limit_parts (a k).2
  have c k := limit_parts (b k).2
  refine ⟨(a 0).1,?_,(c 0).1,?_⟩
  · have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (b 0).1
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (risk_nn _ _ _)] using hh
  · rintro (_|k) hk ε hε
    · omega
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (c k).2 ε hε] with n hn
    intro hkn
    exact (le_iSup _ hkn).trans hn

def CommonPlan (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) (f : Phase d → ℝ)
    (u : ℕ → Phase d → ℝ) (a : ℕ → ℝ) (Q : (n : ℕ) → Config d (I n) → ℝ) : Prop :=
  (∀ j, BumpForm q hq (u j)) ∧
  (∀ j, 0 < a j) ∧ (∀ j, a j < 1) ∧ Tendsto a atTop (𝓝 1) ∧
  (∀ j, ∀ᵐ z, a j * u j z ≤ f z) ∧
  (∀ n, niceQ (Q n)) ∧
  (∀ n (hn : 1 ≤ I n), margLE 1 hn (configMeas (Q n)) = prodLaw (u n) 1) ∧
  (∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ I n,
    klDiv (margLE k hk (configMeas (Q n))) (prodLaw (u n) k) ≤ ε) ∧
  Tendsto (fun n => error s (vlasovEnergy s (u n)) (configMeas (Q n))) atTop (𝓝 0) ∧
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f →
    ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f T Φ,
      (∀ Φ', IsRieszCharSol s f T Φ' → ∀ t ∈ Icc (0:ℝ) T, Φ' t = Φ t) ∧
      ∃ (Ψ : ℕ → ℝ → Phase d → Phase d)
        (hc : ∀ j, ContinuousOn (Function.uncurry (Ψ j)) (Icc 0 T ×ˢ univ)),
        (∀ᶠ j in atTop, IsRieszCharSol s (u j) T (Ψ j)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ z,
          u j z ≠ 0 → ‖Φ t z - Ψ j t z‖ ≤ ε) ∧
        (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
          Tendsto (fun j => ∫ z, φ (charPathOf (hc j) z) ∂(densMeas (u j)))
            atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f)))) ∧
        Tendsto (fun n => risk s (charPathOf (hc n)) (configMeas (Q n))) atTop (𝓝 0) ∧
        Tendsto (fun n => track s T (Ψ n) (configMeas (Q n))) atTop (𝓝 0)

theorem plan_along (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hb : Bumps s q hq f) (hr : CommonRows s q hq I) :
    ∃ u a Q, CommonPlan (I := I) s q hq f u a Q := by
  obtain ⟨u,a,hb,ha,ha1,hat,hle,hϕ⟩ := hb
  have hdate := date_bound (s := s) (f := f) (u := u) (by
    intro T hT hT'
    obtain ⟨_,_,_,Ψ,_,hΨ,-⟩ := hϕ T hT hT'
    exact ⟨Ψ,hΨ⟩)
  obtain ⟨b,S,hb',hS,hS'⟩ := choose_dates (fun j => bump_time hs0 hs (hb j)) hdate
  choose φ hφ P hP using fun j => hr _ (hb (b j)) (S j) (hS j).1 (hS j).2
  obtain ⟨m,hm,hlim⟩ := diagonal _ (fun j k => deviations_limit_along (hP j) k)
  obtain ⟨he,hrr,ht,hk⟩ := decompose_along (u := fun j => u (b j)) (hφ := hφ) (Q := P) (m := m) hlim
  let M (n : ℕ) := b (m n)
  have hM : Tendsto M atTop atTop := hb'.comp hm
  have hprob (n : ℕ) : IsProbabilityMeasure (configMeas (P (m n) n)) := ((hP (m n)).1 n).2.1
  refine ⟨fun n => u (M n),fun n => a (M n),fun n => P (m n) n,
    fun n => hb _,fun n => ha _,fun n => ha1 _,hat.comp hM,fun n => hle _,
    fun n => (hP (m n)).1 n,fun n hn => (hP (m n)).2.1.1 n hn,hk,he,?_⟩
  intro T hT hT'
  obtain ⟨Φ,hΦ,hu,Ψ,hc,hΨ,hz,hw,_⟩ := hϕ T hT hT'
  refine ⟨Φ,hΦ,hu,fun n => Ψ (M n),fun n => hc _,hM.eventually hΨ,
    fun ε hε => hM.eventually (hz ε hε),fun g => (hw g).comp hM,?_⟩
  have happ : ∀ᶠ n in atTop, T ≤ S (m n) ∧ IsRieszCharSol s (u (M n)) T (Ψ (M n)) ∧
      ∀ t ∈ Icc (0:ℝ) T, Ψ (M n) t = φ (m n) t := by
    filter_upwards [hm.eventually (hS' T hT hT'),hM.eventually hΨ] with n hn hsol
    obtain ⟨c,g,hcg⟩ := hb (M n)
    refine ⟨hn,hsol,?_⟩
    exact LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs (c:=c) (h:=g) (hq:=hq) hcg
      hsol (LaneA.rieszCharSol_mono (hφ (m n)) hn)
  refine ⟨?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => risk_nn _ _ _) ?_ hrr
    filter_upwards [happ] with n hn using
      risk_restrict hs0 hn.1 hn.2.1 (hφ (m n)) hn.2.2 (configMeas (P (m n) n))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [happ] with n hn using track_restrict hs0 hn.1 hn.2.2 _

theorem init_blend_along {Q : (n : ℕ) → Measure (Config d (I n))} [∀ n, IsProbabilityMeasure (Q n)]
    {u w : ℕ → Phase d → ℝ} {b : ℕ → ℝ}
    (hu : ∀ n, IsProbDensity (u n)) (hw : ∀ n, IsProbDensity (w n)) (hf : IsProbDensity f)
    (hb : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1)
    (hm : ∀ n, blend (b n) (densMeas (u n)) (densMeas (w n)) = densMeas f)
    (ht : Tendsto b atTop (𝓝 1))
    (h1 : ∀ n (hn : 1 ≤ I n), margLE 1 hn (Q n) = prodLaw (u n) 1)
    (hi : ∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ I n,
      klDiv (margLE k hk (Q n)) (prodLaw (u n) k) ≤ ε) :
    InitAlong I f (fun n => blend (b n) (Q n) (prodLaw (w n) (I n))) := by
  have hμ (n) := restore_densMeas_isProb (hu n)
  have hr (n) := restore_densMeas_isProb (hw n)
  have hν := restore_densMeas_isProb hf
  constructor
  · intro n hn
    rw [blend_marg _ (hw _) hn,h1 n hn]
    exact prod_one_blend (hu _) (hw _) hf (hm _)
  intro k hk ε hε
  have hε' := ENNReal.half_pos hε.ne'
  have hb' : Tendsto (fun n => ENNReal.ofReal (k * Real.binEntropy (b n))) atTop (𝓝 0) := by
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k)
      (entropy_tendsto _ ht) (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hi k hk _ hε',ENNReal.tendsto_nhds_zero.1 hb' _ hε'] with n hn he
  intro hkn
  rw [blend_marg _ (hw _) hkn]
  have : IsProbabilityMeasure (margLE k hkn (Q n)) := by unfold margLE; infer_instance
  exact (entropy_blend (P := margLE k hkn (Q n)) (hb _) (hb1 _) (hm _)).trans
    ((add_le_add (hn hkn) he).trans_eq (ENNReal.add_halves _))

end KineticRiesz.Pro.EqualGrid
