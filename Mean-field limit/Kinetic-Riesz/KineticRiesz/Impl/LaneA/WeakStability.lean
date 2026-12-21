module
public import KineticRiesz.Impl.LaneA.WeakCompare
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

theorem ac_primitive {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} (h : IntegrableOn F (Ioo 0 T)) :
    AbsolutelyContinuousOnInterval (primitive F) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (primitive F) (F t) t := by
  have hf : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (f := F) (b := T) (by finiteness)).mpr h)
  refine ⟨hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hf)] with t ht hh
  exact hh (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
variable {μ ν : ℝ → ProbabilityMeasure X} {V W : ℝ → X → X} {T : ℝ} {S : ℝ → ℝ}

theorem Transport.domination (h : Transport μ ν V W S T)
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) :
    ∃ G : ℝ → ℝ, AbsolutelyContinuousOnInterval G 0 T ∧
      ∀ (φ : X → ℝ), Test (lc a b) φ → ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      |diff (ms μ) (ms ν) φ x - diff (ms μ) (ms ν) φ y| ≤ |G x - G y| := by
  have h0 : HasCompactSupport (fun _ : X => (0 : X)) :=
    exists_compact_iff_hasCompactSupport.mp ⟨∅,isCompact_empty,fun _ _ => rfl⟩
  let E := fun t => a * b * gap μ ν V (fun _ => 0) t
  let G := primitive S + primitive E
  have hE : IntegrableOn E (Ioo 0 T) := (h.err _ contDiff_const h0).const_mul _
  refine ⟨G,(ac_primitive h.pos.le h.source).1.add (ac_primitive h.pos.le hE).1,?_⟩
  have upper (φ : X → ℝ) (hφ : Test (lc a b) φ) (x y : ℝ)
      (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      diff (ms μ) (ms ν) φ y - diff (ms μ) (ms ν) φ x ≤ G y - G x := by
    have hu := h.test_bound contDiff_const h0 ha hb hφ
      (M := 0) (fun z => by simp) hx hy hxy
    simp only [smul_zero,add_zero,mul_zero,zero_mul] at hu
    change _ ≤ primitive S y - primitive S x + (primitive E y - primitive E x) at hu
    simp only [G,Pi.add_apply]
    linarith
  intro φ hφ
  have hφ' : Test (lc a b) (fun z => 1 - φ z) := by
    refine ⟨fun z => sub_nonneg.mpr (hφ.ub z),fun z => sub_le_self _ (hφ.pos z),?_⟩
    intro x y
    rw [sub_sub_sub_cancel_left,(lc_cost ha.le hb).symm]
    exact hφ.diff _ _
  have neg (t : ℝ) :
      diff (ms μ) (ms ν) (fun z => 1 - φ z) t = - diff (ms μ) (ms ν) φ t := by
    unfold diff
    rw [integral_sub (integrable_const _) (lc_int ha.le hb hφ),
      integral_sub (integrable_const _) (lc_int ha.le hb hφ)]
    simp only [integral_const,probReal_univ,one_smul]
    ring
  have both (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      |diff (ms μ) (ms ν) φ y - diff (ms μ) (ms ν) φ x| ≤ |G y - G x| := by
    have hl := upper _ hφ' x y hx hy hxy
    rw [neg,neg] at hl
    exact le_trans (abs_le.mpr ⟨by linarith,upper _ hφ x y hx hy hxy⟩) (le_abs_self _)
  intro x hx y hy
  rcases le_total y x with hxy|hxy
  · exact both y x hy hx hxy
  · rw [abs_sub_comm, abs_sub_comm (G x)]
    exact both x y hx hy hxy

def SmoothFamily (U : ℕ → X → X) : Prop :=
  (∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n)) ∧
  ∀ (ρ : Measure X) [IsFiniteMeasure ρ] (V : X → X), Integrable V ρ →
    ∀ ε : ℝ, 0 < ε → ∃ n, (∫ z, dist (U n z) (V z) ∂ρ) < ε

def PairBound (μ ν : ℝ → ProbabilityMeasure X) (V : ℝ → X → X) (t L : ℝ) : Prop :=
  ∃ B : X → ℝ, Integrable B (ms μ t) ∧ Integrable B (ms ν t) ∧
    ∃ A : Set X, (∀ᵐ z ∂ms μ t, z ∈ A) ∧ (∀ᵐ z ∂ms ν t, z ∈ A) ∧
    (∀ z ∈ A, 0 ≤ B z) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist (V t x) (V t y) ≤ (B x + B y) * dist x y) ∧
    sumInt (ms μ t) (ms ν t) B ≤ L

theorem Transport.approx (h : Transport μ ν V W S T)
    {U : ℕ → X → X} (hu : SmoothFamily U)
    {Q : ℝ → ℝ} (hq : IntegrableOn Q (Ioo 0 T))
    (hbnd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), PairBound μ ν V t (Q t))
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Approx (fun u => D a b (ms μ u) (ms ν u)) (primitive S)
        (primitive (speed μ ν V)) t a (deriv (primitive Q) t) := by
  have he (n : ℕ) : IntegrableOn (fun t => a*b * gap μ ν V (U n) t) (Ioo 0 T) :=
    (h.err _ (hu.1 n).1 (hu.1 n).2).const_mul _
  have hd := ae_all_iff.mpr (fun n => (ac_primitive h.pos.le (he n)).2)
  have hq' := (ac_primitive h.pos.le hq).2
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd hq' ⊢
  filter_upwards [hd,hq',hbnd,h.vel,ae_restrict_mem measurableSet_Ioo] with t hd' hq' h1 hv ht
  obtain ⟨B,hBμ,hBν,A,hAμ,hAν,hpos,hpair,hL⟩ := h1
  rw [hq'.deriv]
  apply approx_of_test_step ha.le hb (ms μ) (ms ν) (primitive S) (primitive (speed μ ν V)) t
    (Q t) (V t) B hBμ hBν A hAμ hAν hpos hpair hL
  intro ε hε
  obtain ⟨n,hn⟩ := hu.2 (ms μ t + ms ν t) (V t) (hv.1.add_measure hv.2)
    (ε/(a*b+1)) (by positivity)
  obtain ⟨hU,hc⟩ := hu.1 n
  have hμ := gap_int hv.1 hU.continuous hc
  have hν := gap_int hv.2 hU.continuous hc
  rw [integral_add_measure hμ hν] at hn
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hU.continuous_fderiv (by simp))
  refine ⟨U n,a*b*M,_,hU.continuous,hμ,hν,?_,hd' n,?_⟩
  · have hp : 0 ≤ sumInt (ms μ t) (ms ν t) (fun x => dist (U n x) (V t x)) :=
      add_nonneg (integral_nonneg fun _ => dist_nonneg) (integral_nonneg fun _ => dist_nonneg)
    rw [lt_div_iff₀ (by positivity)] at hn
    unfold sumInt at hp ⊢
    linarith
  · filter_upwards [self_mem_nhdsWithin,
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const
        (sub_pos.mpr ht.2)] with r hr hrt
    intro φ hφ
    have hrt' : r < T - t := hrt
    have hr' : 0 < r := hr
    have hi := h.test_bound hU hc ha hb hφ hM (Ioo_subset_Icc_self ht)
      (show t+r ∈ Icc 0 T from ⟨by linarith [ht.1],by linarith⟩) (by linarith)
    rw [add_sub_cancel_left] at hi
    linarith

theorem Transport.identification (h : Transport μ ν V W S T)
    (h0 : ms μ 0 = ms ν 0)
    {U : ℕ → X → X} (hu : SmoothFamily U)
    {Q : ℝ → ℝ} (hq : IntegrableOn Q (Ioo 0 T))
    (hbnd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), PairBound μ ν V t (Q t))
    {C : ℝ} (hsrc : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ R : ℝ, TestBound (ms μ t) (ms ν t) R → S t ≤ C * R) :
    ∀ t ∈ Icc (0 : ℝ) T, ms μ t = ms ν t := by
  apply close_curve (ms μ) (ms ν) (C := C) h.pos.le h0 (ac_primitive h.pos.le h.source).1
    (ac_primitive h.pos.le h.cost).1 (ac_primitive h.pos.le hq).1
    (by simp [primitive]) h.domination (h.approx hu hq hbnd)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hsrc
  filter_upwards [(ac_primitive h.pos.le h.source).2,hsrc] with t ht hs
  rw [ht.deriv]
  exact hs

end KineticRiesz.Impl.LaneA.WeakEnvelope
