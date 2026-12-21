module

public import KineticRiesz.Pro.BootContinuity
public import KineticRiesz.Impl.LaneH.RemStab.Clause3
public import KineticRiesz.Impl.LaneA.LemLocal
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

/-! Early part of the conformal bootstrap. At small coupling, a compact-set
comparison alone does not bound the velocity integral. Use the separate, uniform
characteristic comparison to place the entire support in the chosen compact set.
Apply the derivative comparison at both κ and 0 with tolerance one, using the
rapid decay of the one zero-coupling solution to bound the common free reference.
Manuscript, lines 7297–7331 and 7373–7386. -/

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

theorem support_reach (hs : 0 < s ∧ s < d) (hT : 0 ≤ T)
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ∃ w ∈ tsupport f₀, Φ t w = z :=
  perturbed_support_reach (Or.inl hs) ⟨le_rfl,hT⟩ (perturbed_of_smooth hf)
    (KH := 0) (fun _ _ => LipschitzWith.const 0) (fun _ => continuousOn_const) hΦ

theorem unit_support (hs : 0 < s ∧ s < d) (hp : IsProbDensity f₀)
    (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) :
    ∃ R κ₀ : ℝ, 0 ≤ R ∧ 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ →
      ∀ g, IsSmoothRieszSol s κ f₀ 0 1 g →
        ∀ t ∈ Icc (0:ℝ) 1, tsupport (g t) ⊆ closedBall 0 R := by
  obtain ⟨r,hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hl := Impl.LaneA.lem_local s (Or.inl hs) f₀ hp (Or.inl ⟨hsm,hc⟩)
  obtain ⟨κ₀,hκ₀,hcomp⟩ := (hl.2.2.1 0 1 le_rfl zero_le_one).2.1 1 zero_lt_one
  refine ⟨2 * |r| + 1, κ₀, by positivity,hκ₀,?_⟩
  intro k hk g hg t ht
  obtain ⟨g',Φ,hg',hΦ,-,hclose⟩ := hcomp k hk
  rw [(hl.1 k).2 0 1 le_rfl zero_le_one g g' hg hg' t ht]
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  obtain ⟨w,hw,rfl⟩ := support_reach hs zero_le_one hg' hΦ t ht z hz
  have hw' : ‖w‖ ≤ |r| := (mem_closedBall_zero_iff.1 (hr hw)).trans (le_abs_self _)
  have hx := (norm_fst_le w).trans hw'
  have hv := (norm_snd_le w).trans hw'
  have hfree : ‖freeFlow t w‖ ≤ 2 * |r| := by
    unfold freeFlow
    refine norm_prod_le_iff.2 ⟨(norm_add_le _ _).trans ?_, by change ‖w.2‖ ≤ _; linarith [abs_nonneg r]⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w.2)
    linarith
  rw [mem_closedBall_zero_iff]
  linarith [norm_sub_norm_le (Φ t w) (freeFlow t w),hclose t ht w]

theorem unit_derivatives (hs : 0 < s ∧ s < d) (hp : IsProbDensity f₀)
    (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) (m : ℕ) :
    ∃ R B κ₀ : ℝ, 0 ≤ R ∧ 0 < B ∧ 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ →
      ∀ g, IsSmoothRieszSol s κ f₀ 0 1 g →
        ∀ t ∈ Icc (0:ℝ) 1, tsupport (g t) ⊆ closedBall 0 R ∧
          ∀ j ≤ m, ∀ z, ‖iteratedFDeriv ℝ j (g t) z‖ ≤ B := by
  obtain ⟨R,k₁,hR,hk₁,hsupp⟩ := unit_support hs hp hsm hc
  have hl := Impl.LaneA.lem_local s (Or.inl hs) f₀ hp (Or.inl ⟨hsm,hc⟩)
  obtain ⟨k₂,hk₂,hcomp⟩ := (hl.2.2.1 0 1 le_rfl zero_le_one).2.2 m
    (closedBall 0 R) (isCompact_closedBall _ _) 1 zero_lt_one
  obtain ⟨g₀,hg₀,-,h₀⟩ := hcomp 0 (by simpa using hk₂)
  obtain ⟨B,hB⟩ := hg₀.decay m 0
  refine ⟨R,|B|+2,min k₁ k₂,hR,by positivity,lt_min hk₁ hk₂,?_⟩
  intro k hk g hg t ht
  have hS := hsupp k (lt_min_iff.1 hk).1 g hg t ht
  refine ⟨hS,?_⟩
  intro j hj z
  by_cases hz : z ∈ closedBall (0:Phase d) R
  · obtain ⟨g',-,huniq,h'⟩ := hcomp k (lt_min_iff.1 hk).2
    rw [huniq g hg t ht]
    have hA := h' t ht z hz j hj
    have hD := h₀ t ht z hz j hj
    have hG : ‖iteratedFDeriv ℝ j (g₀ t) z‖ ≤ B := by simpa using hB t ht z j hj
    have h1 := norm_sub_norm_le (iteratedFDeriv ℝ j (g' t) z)
      (iteratedFDeriv ℝ j (fun w => f₀ (freeFlow (-t) w)) z)
    have h2 := norm_sub_norm_le (iteratedFDeriv ℝ j (fun w => f₀ (freeFlow (-t) w)) z)
      (iteratedFDeriv ℝ j (g₀ t) z)
    rw [norm_sub_rev] at h2
    linarith [le_abs_self B]
  · rw [iteratedFDeriv_eq_zero_of_norm_gt hS j (lt_of_not_ge (mt mem_closedBall_zero_iff.2 hz)), norm_zero]
    positivity

/-- The bootstrap starts uniformly on the full early-time interval even for
solutions initially supplied on a shorter interval. -/
theorem early_density (hs : 0 < s ∧ s < d) (hp : IsProbDensity f₀)
    (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) (m : ℕ) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ →
      ∀ T > 0, ∀ f, IsSmoothRieszSol s κ f₀ 0 T f →
        ∀ t ∈ Icc 0 T, t ≤ 1 → CkB m C (confDensity f t) := by
  obtain ⟨R,B,κ₁,hR,hB,hκ₁,hb⟩ := unit_derivatives hs hp hsm hc m
  have hl := Impl.LaneA.lem_local s (Or.inl hs) f₀ hp (Or.inl ⟨hsm,hc⟩)
  obtain ⟨κ₂,hκ₂,hex⟩ := (hl.2.2.1 0 1 le_rfl zero_le_one).1
  let D := B * volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2^(d+m)*D, min κ₁ κ₂, by positivity, lt_min hκ₁ hκ₂, ?_⟩
  intro k hk U _ g hg t ht ht1
  obtain ⟨F,hF⟩ := hex k (lt_min_iff.1 hk).2
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht1⟩
  have heq := (hl.1 k).2 0 t le_rfl ht.1 g F
    (IsSmoothRieszSol.restrict hg le_rfl ht.2) (IsSmoothRieszSol.restrict hF le_rfl ht1)
    t ⟨ht.1,le_rfl⟩
  have hcEq : confDensity g t = confDensity F t := by unfold confDensity; rw [heq]
  rw [hcEq, ← peak_iff hF ht', peak_le]
  obtain ⟨hsu,hj⟩ := hb k (lt_min_iff.1 hk).1 F hF t ht'
  intro j hjm
  apply mul_le_mul _ _ _ (by positivity)
  · exact (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith : 1+t ≤ (2:ℝ)) _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hjm d))
  · apply ciSup_le
    intro x
    have hbd := norm_iteratedFDeriv_spatialDensity_le_of_supp (contDiff_slice ht' hF.smooth)
      (perturbed_decay_at (perturbed_of_smooth hF) ht') hR hsu j (hj j hjm) x
    refine hbd.trans (mul_le_of_le_one_right hD ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by apply neg_nonpos.mpr; positivity)
  · obtain ⟨C,hC⟩ := (sol_density_decay hF 0).2 j
    have hbdd : BddAbove (range fun x => ‖iteratedFDeriv ℝ j (spatialDensity (F t)) x‖) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨x,rfl⟩
      simpa using hC ⟨t,ht'⟩ x
    exact (norm_nonneg _).trans (le_ciSup hbdd 0)

#print axioms early_density
end KineticRiesz.Pro.Packet
