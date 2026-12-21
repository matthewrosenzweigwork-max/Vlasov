module

public import KineticRiesz.Pro.BootSupport
public import KineticRiesz.Pro.BootIntegral
public import KineticRiesz.Pro.GlobalForward
public import KineticRiesz.Impl.LaneP.ConvDeriv

/-! Bootstrap closure on the actual solution. The early interval, a priori
continuity for the finite maximum of sup norms, and a uniform spatial-support
radius are proved in the imported modules. The remaining input here is an
estimate only at a late terminal time under the bootstrap hypothesis.
See manuscript lines 7326–7331 and 7587–7591. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.RemStab KineticRiesz.Impl.LaneH.G4b
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ} {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

variable {m : ℕ} {δ M K R : ℝ}

/-- First exit for the weighted conformal density on a single solution.
The improvement need hold only at the right endpoint of each interval. -/
theorem density_bootstrap (hT : 0 < T) (hf : IsSmoothRieszSol s κ f₀ 0 T f)
    (hδ : 0 < δ) {C D : ℝ} (hC : 0 ≤ C) (hM : C < M) (hκ : C + D*κ < M)
    (hear : ∀ t ∈ Icc 0 T, t ≤ 1 → CkB m C (confDensity f t))
    (hlate : ∀ t ∈ Icc 0 T, 1 < t →
      (∀ r ∈ Icc 0 t, CkB m (M * (1+r)^δ) (confDensity f r)) →
      CkB m (C + D*κ*(1+t)^δ) (confDensity f t)) :
    ∀ t ∈ Icc 0 T, CkB m (M * (1+t)^δ) (confDensity f t) := by
  let g := fun t => peak f m t / (1+t)^δ
  have hg : ContinuousOn g (Icc 0 T) := by
    refine (continuousOn_peak hT hf m).div (ContinuousOn.rpow_const (by fun_prop) ?_) ?_
    · intro t ht; exact Or.inl (by linarith [ht.1])
    · intro t ht; exact (Real.rpow_pos_of_pos (by linarith [ht.1]) _).ne'
  have he : ∀ t ∈ Icc 0 T, g t ≤ M ↔ CkB m (M*(1+t)^δ) (confDensity f t) := by
    intro t ht
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _)).trans (peak_iff hf ht)
  have h0 : g 0 < M := by
    have h := (peak_iff hf ⟨le_rfl,hT.le⟩).2 (hear 0 ⟨le_rfl,hT.le⟩ zero_le_one)
    simpa [g] using h.trans_lt hM

  have hstep : ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, g r ≤ M) → g t < M := by
    intro t ht hi
    have h1 := Real.one_le_rpow (show 1 ≤ 1+t by linarith [ht.1]) hδ.le
    have hpos : 0 < (1+t)^δ := zero_lt_one.trans_le h1
    have hb : C ≤ C*(1+t)^δ := le_mul_of_one_le_right hC h1
    apply (div_lt_iff₀ hpos).2
    rcases le_or_gt t 1 with ht1 | ht1
    · exact ((peak_iff hf ht).2 (hear t ht ht1)).trans_lt
        (hb.trans_lt (mul_lt_mul_of_pos_right hM hpos))
    have hh := hlate t ht ht1 (fun r hr => (he r ⟨hr.1,hr.2.trans ht.2⟩).1 (hi r hr))
    refine ((peak_iff hf ht).2 hh).trans_lt ?_
    have h' := mul_lt_mul_of_pos_right hκ hpos
    rw [add_mul] at h'
    exact (add_le_add hb le_rfl).trans_lt h'
  exact fun t ht => (he t ht).1 (Impl.LaneD.L4Boot.bootstrap_cont hg h0 hstep t ht)

theorem ck_mono {N N' : ℝ} {n : ℕ} {q : Pos d → ℝ} (hn : n ≤ m) (hN : N ≤ N')
    (h : CkB m N q) : CkB n N' q :=
  ⟨h.1.of_le (by exact_mod_cast hn),fun j hj x => (h.2 j (hj.trans hn) x).trans hN⟩

#print axioms density_bootstrap

/-- A late-time estimate of a nonnegative quantity evaluated on a solution.
The first constant precedes the bootstrap size. The error coefficient and
the coupling threshold may depend on that size. -/
@[expose] def LateEstimate (s δ : ℝ) (m : ℕ) (g : Phase d → ℝ)
    (H : (Pos d → ℝ) → Pos d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ M > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
    ∀ T > 0, ∀ f, IsSmoothRieszSol s k g 0 T f → ∀ t ∈ Icc 0 T, 1 < t →
      (∀ r ∈ Icc 0 t, CkB m (M*(1+r)^δ) (confDensity f r)) →
      ∀ x, H (confDensity f t) x ≤ C + D*k*(1+t)^δ

theorem late_sum {ι : Type} [Fintype ι] {H : ι → (Pos d → ℝ) → Pos d → ℝ}
    (h : ∀ i, LateEstimate s δ m f₀ (H i)) :
    LateEstimate s δ m f₀ (fun q x => ∑ i, H i q x) := by
  unfold LateEstimate at *
  choose c hc h using h
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i),?_⟩
  intro M hM
  choose D hD h' using fun i => h i M hM
  refine ⟨∑ i, D i,Finset.sum_nonneg (fun i _ => hD i),?_⟩
  filter_upwards [(eventually_all_finset Finset.univ).2 (fun i _ => h' i)] with k hk
  intro T hT F hF t ht ht1 hb x
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi => hk i hi T hT F hF t ht ht1 hb x)

theorem late_mono {H J : (Pos d → ℝ) → Pos d → ℝ}
    (h : LateEstimate s δ m f₀ J)
    (hvalid : ∀ q, ContDiff ℝ m q → ∀ x, H q x ≤ J q x) :
    LateEstimate s δ m f₀ H := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨D,hD,h'⟩ := h L hL
  refine ⟨D,hD,?_⟩
  filter_upwards [h'] with k hk
  intro T hT F hF t ht ht1 hb x
  exact (hvalid _ (hb t ⟨ht.1,le_rfl⟩).1 x).trans (hk T hT F hF t ht ht1 hb x)

/-- Combine finitely many directional bounds without losing uniformity in
the solution, time horizon or coupling. -/
theorem late_orders
    (h : ∀ j ≤ m, ∀ I : Fin j → Fin d,
      LateEstimate s δ m f₀ (fun q x => |pdList (List.ofFn I) q x|)) :
    LateEstimate s δ m f₀
      (fun q x => ∑ j : Fin (m+1), ‖iteratedFDeriv ℝ j.val q x‖) := by
  apply late_sum (H := fun j : Fin (m+1) => fun q x => ‖iteratedFDeriv ℝ j.val q x‖)
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  apply late_mono (late_sum (h j.val hj))
  intro q hq x
  refine (Impl.LaneD.L4Quant.norm_le_sum_coord _).trans ?_
  apply Finset.sum_le_sum
  intro I _
  rw [Impl.LaneP.ConvDeriv.pdList_ofFn_eq _ _ _ (hq.of_le (by exact_mod_cast hj))]
  simp [Impl.LaneD.CoordExp.eb,eV]

theorem late_density
    (h : ∀ j ≤ m, ∀ I : Fin j → Fin d,
      LateEstimate s δ m f₀ (fun q x => |pdList (List.ofFn I) q x|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
    ∀ T > 0, ∀ f, IsSmoothRieszSol s k f₀ 0 T f → ∀ t ∈ Icc 0 T, 1 < t →
      (∀ r ∈ Icc 0 t, CkB m (M*(1+r)^δ) (confDensity f r)) →
      CkB m (C + D*k*(1+t)^δ) (confDensity f t) := by
  obtain ⟨C,hC,h'⟩ := late_orders h
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨D,hD,h''⟩ := h' L hL
  refine ⟨D,hD,?_⟩
  filter_upwards [h''] with k hk
  intro T hT F hF t ht ht1 hb
  refine ⟨(hb t ⟨ht.1,le_rfl⟩).1,?_⟩
  intro j hj x
  refine le_trans ?_ (hk T hT F hF t ht ht1 hb x)
  exact Finset.single_le_sum
    (f := fun i : Fin (m+1) => ‖iteratedFDeriv ℝ i.val (confDensity F t) x‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (m+1)))

/-- Choose the bootstrap size before the coupling, keeping every constant
uniform in T and f. -/
theorem uniform_high_of_late (hs : 0 < s ∧ s < d) (hδ : 0 < δ)
    (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    (h : ∀ j ≤ m, ∀ I : Fin j → Fin d,
      LateEstimate s δ m f₀ (fun q x => |pdList (List.ofFn I) q x|)) :
    ∃ M > 0, ∃ κ₀ > 0, ∀ κ ∈ Ioo 0 κ₀, ∀ T > 0, ∀ f, IsSmoothRieszSol s κ f₀ 0 T f →
      ∀ t ∈ Icc 0 T, CkB m (M*(1+t)^δ) (confDensity f t) := by
  obtain ⟨C₁,k₁,hC₁,hk₁,hear⟩ := early_density hs hp hsm hc m
  obtain ⟨C₂,hC₂,hLate⟩ := late_density h
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  let L := 4*C + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨D,hD,hl⟩ := hLate L hL
  obtain ⟨k₂,hk₂,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hl
  refine ⟨L,hL,min (min k₁ k₂) (1/(D+1)),
    lt_min (lt_min hk₁ hk₂) (by positivity),?_⟩
  intro k hk T hT F hF
  obtain ⟨hk12,hsmall⟩ := lt_min_iff.mp hk.2
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hk12
  have hd : C + D*k < L := by
    unfold L
    linarith [hk.1,(lt_div_iff₀ (by positivity : 0 < D+1)).mp hsmall]
  refine density_bootstrap hT hF hδ hC (by unfold L; linarith) hd ?_ ?_
  · intro t ht ht1
    exact ck_mono le_rfl (le_max_left _ _)
      (hear k (by rwa [abs_of_pos hk.1]) T hT F hF t ht ht1)
  · intro t ht ht1 hb
    have hstep := (show ∀ T > 0, ∀ f, IsSmoothRieszSol s k f₀ 0 T f → ∀ t ∈ Icc 0 T, 1 < t →
      (∀ r ∈ Icc 0 t, CkB m (L*(1+r)^δ) (confDensity f r)) →
      CkB m (C₂ + D*k*(1+t)^δ) (confDensity f t) from hsub ⟨hk.1,h2⟩)
    exact ck_mono le_rfl (add_le_add (le_max_right _ _) le_rfl) (hstep _ hT _ hF _ ht ht1 hb)

#print axioms uniform_high_of_late
end KineticRiesz.Pro.Packet
