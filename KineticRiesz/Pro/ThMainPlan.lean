module

public import KineticRiesz.Pro.ThMainRows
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

def Plan (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) (f : Phase d → ℝ)
    (u : ℕ → Phase d → ℝ) (a : ℕ → ℝ) (Q : (N : ℕ) → Config d N → ℝ) : Prop :=
  (∀ j, BumpForm q hq (u j)) ∧
  (∀ j, 0 < a j) ∧ (∀ j, a j < 1) ∧ Tendsto a atTop (𝓝 1) ∧
  (∀ j, ∀ᵐ z, a j * u j z ≤ f z) ∧
  (∀ N, (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
    IsSymmetric (configMeas (Q N)) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N) ∧
    HasCompactSupport (Q N)) ∧
  (q = 0 → ∀ N, Q N = prodDensity (u N)) ∧
  (∀ n, marg 1 n (configMeas (Q (1+n))) = prodLaw (u (1+n)) 1) ∧
  (∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (configMeas (Q (k+n))))
      (prodLaw (u (k+n)) k)) atTop (𝓝 0)) ∧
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
        (∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
          etvDist (pushDensity (u j) (Ψ j) t) (pushDensity f Φ t) ≤ ε) ∧
        Tendsto (fun n => risk s (charPathOf (hc n)) (configMeas (Q n))) atTop (𝓝 0) ∧
        Tendsto (fun n => track s T (Ψ n) (configMeas (Q n))) atTop (𝓝 0) ∧
        (q = 0 → ∀ k, 1 ≤ k → Tendsto (fun n => tvErr s T (configMeas (Q n))
          (fun t => pushDensity (u n) (Ψ n) t) k) atTop (𝓝 0))

theorem plan (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hb : Bumps s q hq f) (hr : rows s q hq) :
    ∃ u a Q, Plan s q hq f u a Q := by
  obtain ⟨u,a,hb,ha,ha1,hat,hle,hϕ⟩ := hb
  have hdate := date_bound (s := s) (f := f) (u := u) (by
    intro T hT hT'
    obtain ⟨_,_,_,Ψ,_,hΨ,-⟩ := hϕ T hT hT'
    exact ⟨Ψ,hΨ⟩)
  obtain ⟨b,S,hb',hS,hS'⟩ := choose_dates (fun j => bump_time hs0 hs (hb j)) hdate
  choose φ hφ P hP using fun j => hr _ (hb (b j)) (S j) (hS j).1 (hS j).2
  obtain ⟨m,hm,hlim⟩ := diagonal _ (fun j k => deviations_limit (hP j) k)
  obtain ⟨he,hrr,ht,hk,hv⟩ := decompose (u := fun j => u (b j)) (hφ := hφ)
    (Q := P) (m := m) (q := q) hlim

  let M (n : ℕ) := b (m n)
  have hM : Tendsto M atTop atTop := hb'.comp hm
  have hprob (n) : IsProbabilityMeasure (configMeas (P (m n) n)) := ((hP (m n)).1 n).2.1
  refine ⟨fun n => u (M n), fun n => a (M n), fun n => P (m n) n,
    fun n => hb _, fun n => ha _, fun n => ha1 _, hat.comp hM, fun n => hle _,
    fun n => (hP (m n)).1 n, fun h n => ((hP (m n)).2.2.2.2.2 h).1 n,
    fun n => (hP (m (1+n))).2.1.1 n, hk, he, ?_⟩
  intro T hT hT'
  obtain ⟨Φ,hΦ,hu,Ψ,hc,hΨ,hz,hw,htv⟩ := hϕ T hT hT'
  refine ⟨Φ,hΦ,hu,fun n => Ψ (M n), fun n => hc _, hM.eventually hΨ,
    fun ε hε => hM.eventually (hz ε hε), fun g => (hw g).comp hM,
    fun ε hε => hM.eventually (htv ε hε), ?_⟩
  have happ : ∀ᶠ n in atTop, T ≤ S (m n) ∧ IsRieszCharSol s (u (M n)) T (Ψ (M n)) ∧
      ∀ t ∈ Icc (0:ℝ) T, Ψ (M n) t = φ (m n) t := by
    filter_upwards [hm.eventually (hS' T hT hT'), hM.eventually hΨ] with n hn hsol
    obtain ⟨c,g,hcg⟩ := hb (M n)
    refine ⟨hn, hsol, ?_⟩
    exact LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs (c := c) (h := g) (hq := hq) hcg
      hsol (LaneA.rieszCharSol_mono (hφ (m n)) hn)
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => risk_nn _ _ _) ?_ hrr
    filter_upwards [happ] with n hn using
      risk_restrict hs0 hn.1 hn.2.1 (hφ (m n)) hn.2.2 (configMeas (P (m n) n))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [happ] with n hn using track_restrict hs0 hn.1 hn.2.2 _
  · intro h k hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv h k hk)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [happ] with n hn using tv_restrict hs0 hn.1 _ hn.2.2 _ _

