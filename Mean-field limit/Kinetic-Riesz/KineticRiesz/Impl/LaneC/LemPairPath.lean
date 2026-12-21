module

public import KineticRiesz.Impl.LaneC.LemPairAux
public import KineticRiesz.Impl.LaneA.ForceCont
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.LaneC.Sec2.AAt

/-!
# lem:pair, row 7: existence and uniqueness of the pair path under the standing hypotheses

Discharges the force premises of `exists_pairPath` / `pairPath_unique` from a class solution:
D's `forceC1` (uniform `C¹` bounds) and A's `weightedCharSol_force_continuousOn` (time continuity).
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

theorem s_lt_of_eqRange {s : ℝ} (hr : EqRange d s) : s < (d : ℝ) - 1 := by
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h5, h⟩
  · have h4 : (4 : ℝ) < Real.sqrt 22 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    push_cast; linarith
  · norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
  · have : (5 : ℝ) ≤ d := by exact_mod_cast h5
    linarith

/-- The first two conjuncts of `lem_pair` (existence and uniqueness of the pair path, l.1278-1285)
on any window `[u₀,t] ⊆ [0,T]` of length `≤ 1/2`, for `0 < R ≤ 1`. -/
theorem pairPath_existsUnique (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ) {χ : Pos d → ℝ}
    (hχ : IsRadialCutoff χ) {N : ℕ} (hN : 2 ≤ N) {R u₀ t : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hu₀ : 0 ≤ u₀) (hut : u₀ ≤ t) (htT : t ≤ T) (hh : t - u₀ ≤ 1 / 2) :
    ∃ P : Phase d × Phase d → ℝ → Phase d × Phase d, IsPairPath K χ f N R u₀ t P ∧
      ∀ P', IsPairPath K χ f N R u₀ t P' → ∀ zz, ∀ u ∈ Icc u₀ t, P' zz u = P zz u := by
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hKreg hs0 hK hrange hw hf
  obtain ⟨CR, -, hCR⟩ := lipschitz_KR hd hs0 hKreg hK hχ
  have hsub : Icc u₀ t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hu₀ htT
  have hL : ∀ u ∈ Icc u₀ t, LipschitzWith C (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hC u (hsub hu)).1.differentiable one_ne_zero)
      (fun x => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hC u (hsub hu)).2.1 x).2)
  obtain ⟨P, hP⟩ := exists_pairPath (B := max (C : ℝ) (CK * R ^ (-(1 + s)))) (L := C)
    (LR := (CR * R ^ (-(2 + s))).toNNReal) hN hut hh hL
    (fun u hu x => ((hC u (hsub hu)).2.1 x).1.trans (le_max_left _ _))
    (fun x => (KineticRiesz.LaneA.weightedCharSol_force_continuousOn hd hKreg hK
      (s_lt_of_eqRange hrange) hw hf x).mono hsub)
    (hCR R hR hR1) (fun y => (norm_KR_le hd hs0 hK hχ hR hR1 y).trans (le_max_right _ _))
  exact ⟨P, hP, fun P' hP' =>
    pairPath_unique (fun u hu => hL u (Ioc_subset_Icc_self hu)) (hCR R hR hR1) hN hP hP'⟩

/-! ### Row 9: the two-time flow is Lipschitz, the cocycle identity, and `a_u` along the pair path -/

theorem phaseField_lip {F : Pos d → Pos d} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith (max 1 L) (fun y : Phase d => (y.2, F y.1)) := by
  have := (LipschitzWith.prod_snd (α := Pos d) (β := Pos d)).prodMk
    (hF.comp (LipschitzWith.prod_fst (α := Pos d) (β := Pos d)))
  simpa [mul_one] using this

/-- Backward Gronwall for two trajectories of the two-time flow on `[0,u]`. -/
theorem flow_dist_le {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {L : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (u t t' : Icc (0 : ℝ) T) (z z' : Phase d) :
    ∀ r ∈ Icc (0 : ℝ) u, dist (Z (projIcc 0 (T : ℝ) T.2 r) t z) (Z (projIcc 0 (T : ℝ) T.2 r) t' z') ≤
      dist (Z u t z) (Z u t' z') * Real.exp (max 1 (L : ℝ) * (u - r)) := by
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc le_rfl u.2.2
  have hder : ∀ (t : Icc (0 : ℝ) T) (z : Phase d), ∀ r ∈ Icc (0 : ℝ) u,
      HasDerivWithinAt (fun r => Z (projIcc 0 (T : ℝ) T.2 r) t z)
        ((Z (projIcc 0 (T : ℝ) T.2 r) t z).2,
          vlasovForce K (f r) (Z (projIcc 0 (T : ℝ) T.2 r) t z).1) (Icc 0 (u : ℝ)) r := by
    intro t z r hr
    have hrT : r ∈ Icc 0 (T : ℝ) := hsub hr
    have hp : projIcc 0 (T : ℝ) T.2 r = ⟨r, hrT⟩ := projIcc_of_mem _ hrT
    rw [hp]
    exact ((hZ t z).2 ⟨r, hrT⟩).mono hsub
  have hpu : projIcc 0 (T : ℝ) T.2 u = u := projIcc_val _ u
  intro r hr
  have key := dist_le_backward_ODE (v := fun r y => (y.2, vlasovForce K (f r) y.1))
    (K := max 1 L) (εf := 0) (εg := 0) (δ := dist (Z u t z) (Z u t' z'))
    (fun r hr => phaseField_lip (hL r (hsub (Ioc_subset_Icc_self hr))))
    (hder t z) (fun _ _ => by rw [dist_self]) (hder t' z') (fun _ _ => by rw [dist_self])
    (by simp only [hpu]; exact le_rfl) r hr
  rwa [add_zero, gronwallBound_ε0] at key

/-- The cocycle identity `Z_{0,u} ∘ Z_{u,t} = Z_{0,t}`. -/
theorem flow_cocycle_zero {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {L : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (u t : Icc (0 : ℝ) T) (z : Phase d) :
    Z ⟨0, left_mem_Icc.2 T.2⟩ u (Z u t z) = Z ⟨0, left_mem_Icc.2 T.2⟩ t z := by
  have h := flow_dist_le hZ hL u u t (Z u t z) z 0 ⟨le_rfl, u.2.1⟩
  rw [(hZ u (Z u t z)).1, dist_self, zero_mul] at h
  have hp : projIcc 0 (T : ℝ) T.2 0 = ⟨0, left_mem_Icc.2 T.2⟩ :=
    projIcc_of_mem _ (left_mem_Icc.2 T.2)
  rw [hp] at h
  exact dist_le_zero.1 h

/-- `Z_{0,u}` is `e^{max(1,L) u}`-Lipschitz. -/
theorem flow_zero_lip {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {L : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (u : Icc (0 : ℝ) T) (z z' : Phase d) :
    dist (Z ⟨0, left_mem_Icc.2 T.2⟩ u z) (Z ⟨0, left_mem_Icc.2 T.2⟩ u z') ≤
      dist z z' * Real.exp (max 1 (L : ℝ) * T) := by
  have h := flow_dist_le hZ hL u u u z z' 0 ⟨le_rfl, u.2.1⟩
  rw [(hZ u z).1, (hZ u z').1] at h
  have hp : projIcc 0 (T : ℝ) T.2 0 = ⟨0, left_mem_Icc.2 T.2⟩ :=
    projIcc_of_mem _ (left_mem_Icc.2 T.2)
  rw [hp] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [u.2.2]

/-- `a_u = a₀ ∘ Z_{0,u}` for `u ∈ [0,T]`. -/
theorem aAt_eq {T : ℝ≥0} {a₀ : Phase d → ℝ} {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (x : Phase d) :
    aAt a₀ Z u x = a₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ ⟨u, hu⟩ x) := by
  unfold aAt
  congr 2
  apply Subtype.ext
  exact congrArg Subtype.val (projIcc_of_mem T.2 hu)

/-- `a_u(y)` versus `a_t(z)` when `y` is near `Z_{u,t} z`. -/
theorem aAt_near {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {L La : ℝ≥0}
    {a₀ : Phase d → ℝ} {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (ha : LipschitzWith La a₀) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (y z : Phase d) {D : ℝ} (hy : dist y (Z ⟨u, hu⟩ ⟨t, ht⟩ z) ≤ D) :
    |aAt a₀ Z u y - aAt a₀ Z t z| ≤ La * Real.exp (max 1 (L : ℝ) * T) * D := by
  rw [aAt_eq hu, aAt_eq ht, ← flow_cocycle_zero hZ hL ⟨u, hu⟩ ⟨t, ht⟩ z, ← Real.dist_eq]
  refine (ha.dist_le_mul _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ La.2
  refine (flow_zero_lip hZ hL ⟨u, hu⟩ _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

/-- Row 9: `a_u` along the pair path versus `a_t` at the endpoint (l.1328-1333):
`|a_u(x_i(u)) - a_t(z_i)| ≤ L_a e^{max(1,L)T} ε (t-u) e^{max(1,L)(t-u)}`. -/
theorem aAt_pairPath_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t ε : ℝ} {T : ℝ≥0} {L La : ℝ≥0} {a₀ : Phase d → ℝ}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (ha : LipschitzWith La a₀)
    (hP : IsPairPath K χ f N R u₀ t P) (hu₀ : 0 ≤ u₀) (ht : t ∈ Icc (0 : ℝ) T)
    (hε : ∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ ε) (hε0 : 0 ≤ ε) (zz : Phase d × Phase d) :
    ∀ u ∈ Icc u₀ t,
      |aAt a₀ Z u (P zz u).1 - aAt a₀ Z t zz.1| ≤
        La * Real.exp (max 1 (L : ℝ) * T) * (ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u))) ∧
      |aAt a₀ Z u (P zz u).2 - aAt a₀ Z t zz.2| ≤
        La * Real.exp (max 1 (L : ℝ) * T) * (ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u))) := by
  intro u hu
  have huT : u ∈ Icc 0 (T : ℝ) := ⟨hu₀.trans hu.1, hu.2.trans ht.2⟩
  have hLu : ∀ r ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f r)) := fun r hr =>
    hL r ⟨hu₀.trans hr.1.le, hr.2.trans ht.2⟩
  have hp : projIcc 0 (T : ℝ) T.2 u = ⟨u, huT⟩ := projIcc_of_mem _ huT
  have hD : dist (P zz u) (Z ⟨u, huT⟩ ⟨t, ht⟩ zz.1, Z ⟨u, huT⟩ ⟨t, ht⟩ zz.2) ≤
      ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u)) := by
    have h0 := pairPath_dist_flow hZ hP hu₀ ht hLu hε hε0 zz u hu
    rw [hp] at h0
    exact h0
  have hD1 : dist (P zz u).1 (Z ⟨u, huT⟩ ⟨t, ht⟩ zz.1) ≤
      ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u)) :=
    (pair_dist_fst_le (P zz u) (Z ⟨u, huT⟩ ⟨t, ht⟩ zz.1, Z ⟨u, huT⟩ ⟨t, ht⟩ zz.2)).trans hD
  have hD2 : dist (P zz u).2 (Z ⟨u, huT⟩ ⟨t, ht⟩ zz.2) ≤
      ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u)) :=
    (pair_dist_snd_le (P zz u) (Z ⟨u, huT⟩ ⟨t, ht⟩ zz.1, Z ⟨u, huT⟩ ⟨t, ht⟩ zz.2)).trans hD
  exact ⟨aAt_near hZ hL ha huT ht (P zz u).1 zz.1 hD1, aAt_near hZ hL ha huT ht (P zz u).2 zz.2 hD2⟩

end KineticRiesz.Impl.LaneC.LemPairAux
