module

public import KineticRiesz.Pro.ThMainUpgrade
public import KineticRiesz.Pro.MainCSubcritical
public import KineticRiesz.Impl.LaneE.TMaxRange
public import KineticRiesz.Pro.ThMainUpper
public import KineticRiesz.Pro.ThMainWeighted
public import KineticRiesz.Pro.ThMainPush
public import KineticRiesz.Pro.ThMainPosition
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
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

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

theorem tracking_iid (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    {w : Phase d → ℝ} {u : ℝ → Phase d → ℝ}
    (hu : IsWeightedCharSol (rieszForce s) w f T u Φ)
    (hm : ∀ N, ∀ t : Icc (0:ℝ) T, AEMeasurable (fun Z => particlePath (odeField s 1) T Z t)
      (prodLaw f N))
    (hcont : ∀ t : Icc (0:ℝ) T, ContiguousTo
      (fun N => lawAt (odeField s 1) T (prodLaw f N) t) (prodLaw (u t)))
    (ha : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun N => prodLaw f N {Z | η ≤ avgPath s T Φ Z})
      atTop (𝓝 0)) :
    Tracking (fun N => N) (fun _ => odeField s 1) T (prodLaw f) (fun t => Φ t) := by
  have := restore_densMeas_isProb hf
  have hπ (N : ℕ) : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hnc (N : ℕ) : ∀ᵐ Z ∂prodLaw f N, NoCollision Z :=
    restoring_noCollision hd hf zero_lt_one (densMeas f) (by simp) N
  have he := (iid_energy hd hs0 hs hf hfc hfs).2
  refine tracking_upgrade hd hs0 hs hf hfc hfs hT hΦ (init_iid hf)
    (fun n => prod_symm n hf) hnc he ha ?_
  obtain ⟨R, -, -, hR, -⟩ := slab_compact hfs hΦ
  intro t
  have hc := (hu.regular t t.2).1.continuous
  have hψ := (hu.flow_continuous t t.2).measurable
  have h0 := hu.nonneg t t.2
  have hmap : (densMeas f).map (Φ t) = densMeas (u t) := hu.pushforward t t.2
  obtain ⟨-,hs',hp⟩ := push_compact hf hfc.measurable hψ hc h0 hmap (hR t)
  have := restore_densMeas_isProb hp
  have hπ' (N : ℕ) : IsProbabilityMeasure (prodLaw (u t) N) := by unfold prodLaw; infer_instance
  exact ⟨u t, hc, h0, hmap, law_energy_eq hs0 t hnc (fun N => hm N t)
    (hcont t) he (iid_energy hd hs0 hs hp hc hs').2⟩

theorem range_zero (hd : 2 ≤ d) (horb : orbitExcess d 0 s < 1 / 4) : EqRange d s := by
  unfold orbitExcess at horb
  have h := (le_max_left _ _).trans_lt horb
  simp only [Nat.cast_zero, add_zero] at h
  rcases eq_or_lt_of_le hd with rfl|hd
  · refine .inl ⟨rfl,?_⟩
    norm_num at h
    have hs : √22 ≤ 19/4 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    linarith
  rcases eq_or_lt_of_le (show 3 ≤ d by omega) with rfl|hd
  · exact .inr (.inl ⟨rfl,by norm_num at h; linarith⟩)
  rcases eq_or_lt_of_le (show 4 ≤ d by omega) with rfl|hd
  · exact .inr (.inr (.inl ⟨rfl,by norm_num at h; linarith⟩))
  exact .inr (.inr (.inr ⟨by omega,by linarith⟩))


theorem rows_subcritical (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hpd : (1+s)*2 < d) : rows s q hq := by
  have hr : EqRange d s := range_zero hd (by
    unfold orbitExcess
    simp only [Nat.cast_zero,add_zero]
    exact max_lt (by linarith) (by norm_num))
  intro μ hb T hT hT'
  obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hT'
  obtain ⟨w,u,hw,hl,ht,hu,hu'⟩ := weighted_bump hd hs0 hs hb hT hΦ
  obtain ⟨hf,hfs,hfc⟩ := bump_props hb
  have := restore_densMeas_isProb hf
  have hπ (N : ℕ) : IsProbabilityMeasure (prodLaw μ N) := by unfold prodLaw; infer_instance
  obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d:=d) hs0
  obtain ⟨v,Ψ,hv,hun,hprop⟩ := MainC.thm_main_subcritical hd (rieszForce s) s hs0
    (contDiffOn_rieszForce s) CK hK hr w μ hw hl T hT ht (prodLaw μ) hπ
    (fun _ _ h => h) hpd
  have he := hun u Φ hu
  obtain ⟨-,ha,⟨hm,hcont⟩,htv⟩ := hprop (fun N => (N:ℝ)⁻¹) (Or.inr rfl)
  have hpath : ∀ η : ℝ≥0∞, 0 < η → Tendsto
      (fun N => prodLaw μ N {Z | η ≤ avgPath s T Φ Z}) atTop (𝓝 0) := by
    intro η hη
    simp only [avgPath,odeField,one_div,fun t : Icc (0:ℝ) T => (he t t.2).2]
    exact ha η hη
  have ht' : Tracking (fun N => N) (fun _ => odeField s 1) T (prodLaw μ) (fun t => Φ t) := by
    refine tracking_iid hd hs0 hs hf hfs.continuous hfc hT hΦ hu ?_ ?_ hpath
    · simp only [odeField,one_div]
      exact hm
    intro t
    simp only [odeField,one_div,(he t t.2).1]
    exact hcont (fun _ => t)
  refine ⟨Φ,hΦ,_,iid_row hd hs0 hs hb hΦ hpath ht' (fun _ k hk ε hε => ?_)⟩
  have hlim : Tendsto (fun N : ℕ => (k:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [htv (fun n => prod_symm n hf) (fun _ => k) (fun _ => hk) hlim ε hε]
    with N hN
  intro hkn t
  rw [← hu' t t.2, (he t t.2).1,odeField,one_div]
  exact hN hkn t

#print axioms tracking_iid
#print axioms rows_subcritical

