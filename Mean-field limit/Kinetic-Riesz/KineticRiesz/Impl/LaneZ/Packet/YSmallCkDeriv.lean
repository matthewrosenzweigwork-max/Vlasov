module

public import KineticRiesz.Impl.LaneZ.Packet.FdBFin
public import KineticRiesz.Impl.LaneZ.Packet.ParamIntFin
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneH.Packet.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# lem:packet S-D2 (`ysmall_Ck`), file 3: the differentiated integral equation and the elementary bounds (lane Z, Sonnet 5.5)

Source: l.7355-7360, `D^k(Y_u - ξ - u w) = λ ∫_0^u (u-v) a(v) D^k(E_v ∘ Y_v) dv`, `a(v) = (1-v)^(s-2)`; eq:integrability l.7344-7347.
Plan: Workers/H/notes/P12_P16_SPLIT.txt, S-D2.

* `Zfun Y u = (p ↦ Y u p - ξ - u w)` (`p = (ξ, w)`), `Laff u` the linear map `(ξ, w) ↦ ξ + u w`;
* `norm_iteratedFDeriv_Y_le`: for `l ≥ 1`, `‖D^l Y_u‖ ≤ ‖D^l Zfun‖ + 2` (`‖Laff u‖ ≤ 2` and `D^l Laff = 0` for `l ≥ 2`);
* `norm_weighted_integral_le`: `‖∫_0^u (u-v)(1-v)^(s-2) T v dv‖ ≤ K/(s-δ)` if `‖T v‖ ≤ K (1-v)^(-δ)`
  (generic codomain version of lane P's `integrand_le` + staged `integral_one_sub_rpow_le`);
* `Z_deriv_formula`: under the integral equation and state regularity (slices `C^N`, jointly continuous state derivatives of order `≤ N` on
  `Icc 0 u* × univ`), for every `k ≤ N` the `k`-th state derivative of `Zfun Y u` is `λ ∫_0^u (u-v) a(v) D^k(E_v ∘ Y_v) dv`;
* `Z_zero_bound`: the order-zero bound `‖Zfun Y u q‖ ≤ |λ| M/(s-δ)`.

No frozen statement; internal helpers.
-/

set_option autoImplicit false

public section

open MeasureTheory intervalIntegral Set Filter Topology KineticRiesz

namespace KineticRiesz.Impl.LaneZ.Packet

variable {d : ℕ}

/-- `Zfun Y u = Y_u - ξ - u w` as a function of the phase `(ξ, w)`. -/
@[expose] def Zfun (Y : ℝ → Phase d → Pos d) (u : ℝ) : Phase d → Pos d :=
  fun p => Y u p - p.1 - u • p.2

/-- The linear part `(ξ, w) ↦ ξ + u w`. -/
@[expose] noncomputable def Laff (d : ℕ) (u : ℝ) : Phase d →L[ℝ] Pos d :=
  ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + u • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)

theorem Laff_apply (u : ℝ) (p : Phase d) : Laff d u p = p.1 + u • p.2 := by
  simp [Laff]

theorem Zfun_eq (Y : ℝ → Phase d → Pos d) (u : ℝ) :
    Zfun Y u = fun p => Y u p - Laff d u p := by
  funext p
  simp only [Zfun, Laff_apply]
  abel

theorem norm_Laff_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : ‖Laff d u‖ ≤ 2 := by
  unfold Laff
  refine (norm_add_le _ _).trans ?_
  have hfst : ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simpa using norm_fst_le p)
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simpa using norm_snd_le p)
  have h2 : ‖u • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc u * ‖ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤ 1 * 1 :=
          mul_le_mul h1 hsnd (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith

theorem iteratedFDeriv_clm_succ_succ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (n : ℕ) (q : E) :
    iteratedFDeriv ℝ (n + 1 + 1) (⇑L) q = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have h : (fun y => fderiv ℝ (⇑L) y) = fun _ => L := funext fun y => L.fderiv
  simp only [Function.comp_apply, h, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact LinearIsometryEquiv.map_zero _

theorem norm_iteratedFDeriv_Laff_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {l : ℕ} (hl : 1 ≤ l) (q : Phase d) :
    ‖iteratedFDeriv ℝ l (⇑(Laff d u)) q‖ ≤ 2 := by
  rcases l with _ | _ | l
  · omega
  · rw [norm_iteratedFDeriv_one, (Laff d u).fderiv]
    exact norm_Laff_le h0 h1
  · rw [iteratedFDeriv_clm_succ_succ, norm_zero]; norm_num

theorem contDiff_Zfun {N : ℕ} {Y : ℝ → Phase d → Pos d} {u : ℝ} (hY : ContDiff ℝ (N : WithTop ℕ∞) (Y u)) :
    ContDiff ℝ (N : WithTop ℕ∞) (Zfun Y u) := by
  rw [Zfun_eq]
  exact hY.sub (Laff d u).contDiff

/-- For `l ≥ 1`, `D^l Y_u = D^l Zfun + D^l Laff`, so `‖D^l Y_u‖ ≤ ‖D^l Zfun‖ + 2`. -/
theorem norm_iteratedFDeriv_Y_le {Y : ℝ → Phase d → Pos d} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {l : ℕ}
    (hl : 1 ≤ l) (hY : ContDiff ℝ (l : WithTop ℕ∞) (Y u)) (q : Phase d) :
    ‖iteratedFDeriv ℝ l (Y u) q‖ ≤ ‖iteratedFDeriv ℝ l (Zfun Y u) q‖ + 2 := by
  have hZ := contDiff_Zfun hY
  have hsplit : Y u = fun p => Zfun Y u p + Laff d u p := by
    funext p
    simp only [Zfun_eq, sub_add_cancel]
  have hL : ContDiff ℝ (l : WithTop ℕ∞) (⇑(Laff d u)) := (Laff d u).contDiff
  calc ‖iteratedFDeriv ℝ l (Y u) q‖
      = ‖iteratedFDeriv ℝ l (fun p => Zfun Y u p + Laff d u p) q‖ := by rw [← hsplit]
    _ = ‖iteratedFDeriv ℝ l (Zfun Y u + ⇑(Laff d u)) q‖ := rfl
    _ = ‖iteratedFDeriv ℝ l (Zfun Y u) q + iteratedFDeriv ℝ l (⇑(Laff d u)) q‖ := by
        rw [iteratedFDeriv_add_apply hZ.contDiffAt hL.contDiffAt]
    _ ≤ ‖iteratedFDeriv ℝ l (Zfun Y u) q‖ + ‖iteratedFDeriv ℝ l (⇑(Laff d u)) q‖ := norm_add_le _ _
    _ ≤ ‖iteratedFDeriv ℝ l (Zfun Y u) q‖ + 2 := by
        gcongr; exact norm_iteratedFDeriv_Laff_le h0 h1 hl q

/-- Generic-codomain version of the integrand bound behind `eq:Ysmall` (l.7344-7350). -/
theorem norm_weighted_integral_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s δ u K : ℝ} (hδ : δ < s) (hu0 : 0 ≤ u) (hu1 : u < 1) (T : ℝ → V)
    (hT : ∀ v ∈ Icc (0 : ℝ) u, ‖T v‖ ≤ K * (1 - v) ^ (-δ)) :
    ‖∫ v in (0 : ℝ)..u, ((u - v) * (1 - v) ^ (s - 2)) • T v‖ ≤ K / (s - δ) := by
  have hK : 0 ≤ K := by
    have h := hT 0 ⟨le_rfl, hu0⟩
    simp only [sub_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hcont : ContinuousOn (fun v : ℝ => K * (1 - v) ^ (s - 1 - δ)) (uIcc 0 u) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) ?_)
    intro v hv
    left
    rw [uIcc_of_le hu0] at hv
    have : v ≤ u := hv.2
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le hu0
    (f := fun v => ((u - v) * (1 - v) ^ (s - 2)) • T v)
    (g := fun v => K * (1 - v) ^ (s - 1 - δ)) (μ := volume)
    (Filter.Eventually.of_forall (fun v hv => by
      have hv0 : 0 ≤ v := hv.1.le
      have hvu : v ≤ u := hv.2
      have hpos : 0 < 1 - v := by linarith
      have hTv := hT v ⟨hv0, hvu⟩
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u - v),
        abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have h2 : 0 ≤ (1 - v) ^ (s - 2) := Real.rpow_nonneg hpos.le _
      have h1 : (u - v) * (1 - v) ^ (s - 2) * ‖T v‖ ≤
          (1 - v) * (1 - v) ^ (s - 2) * (K * (1 - v) ^ (-δ)) := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      have h3 : (1 - v) ^ (s - 1 - δ) = (1 - v) ^ (1 : ℝ) * (1 - v) ^ (s - 2) * (1 - v) ^ (-δ) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1
        ring
      rw [h3, Real.rpow_one]
      ring))
    (hcont.intervalIntegrable)
  have hP1 := KineticRiesz.Impl.LaneH.Packet.integral_one_sub_rpow_le (s := s) (δ := δ) (u := u) hδ hu1.le
  have hmul : ∫ v in (0 : ℝ)..u, K * (1 - v) ^ (s - 1 - δ) =
      K * ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - 1 - δ) := intervalIntegral.integral_const_mul _ _
  refine hint.trans ?_
  rw [hmul]
  calc K * ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - 1 - δ) ≤ K * (1 / (s - δ)) :=
        mul_le_mul_of_nonneg_left hP1 hK
    _ = K / (s - δ) := by ring

/-- Order zero: `‖Y_u - ξ - u w‖ ≤ |λ| M/(s-δ)` from the integral equation (the case `k = 0`; same as lane P's `ysmall_bound`
but needing only the order-zero bound of `E_v`). -/
theorem Z_zero_bound {s δ lam M ustar : ℝ} (hδ : δ < s) (hu1 : ustar < 1)
    (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d)
    (hE0 : ∀ v ∈ Icc (0 : ℝ) ustar, ∀ y, ‖E v y‖ ≤ M * (1 - v) ^ (-δ))
    (hIE : ∀ p : Phase d, ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u p = p.1 + u • p.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ustar) (q : Phase d) :
    ‖Zfun Y u q‖ ≤ |lam| * (M / (s - δ)) := by
  have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
  have hrepr : Zfun Y u q = lam • ∫ v in (0 : ℝ)..u, ((u - v) * (1 - v) ^ (s - 2)) • E v (Y v q) := by
    have e : ∀ v, ((u - v) * (1 - v) ^ (s - 2)) • E v (Y v q) =
        (u - v) • ((1 - v) ^ (s - 2) • E v (Y v q)) := fun v => (smul_smul _ _ _).symm
    simp only [e, Zfun]
    rw [hIE q u hu]
    abel
  rw [hrepr, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact norm_weighted_integral_le hδ hu.1 hu1' (fun v => E v (Y v q))
    (fun v hv => hE0 v ⟨hv.1, hv.2.trans hu.2⟩ _)


/-- **The differentiated integral equation (l.7355-7358).**  Under the integral equation and the state regularity of `E`, `Y`
(slices `C^N`, state derivatives of order `≤ N` jointly continuous on `Icc 0 u* × univ`), for every `k ≤ N`,
`D^k(Y_u - ξ - u w) = λ ∫_0^u (u-v) a(v) D^k(E_v ∘ Y_v) dv`. -/
theorem Z_deriv_formula {N : ℕ} {s lam ustar : ℝ} (hu0 : 0 ≤ ustar) (hu1 : ustar < 1)
    (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d)
    (hEs : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ (N : WithTop ℕ∞) (E v))
    (hEc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Pos d))))
    (hYs : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ (N : WithTop ℕ∞) (Y v))
    (hYc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Phase d))))
    (hIE : ∀ p : Phase d, ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u p = p.1 + u • p.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ustar) {k : ℕ} (hk : k ≤ N) (q : Phase d) :
    iteratedFDeriv ℝ k (Zfun Y u) q = lam • ∫ v in (0 : ℝ)..u,
      ((u - v) * (1 - v) ^ (s - 2)) • iteratedFDeriv ℝ k (fun p => E v (Y v p)) q := by
  have hEJ := jcn_clamp hu0 hEs hEc
  have hYJ := jcn_clamp hu0 hYs hYc
  have hGJ := hEJ.comp hYJ
  -- the weight, clamped
  set c : ℝ → ℝ := clampI ustar with hc
  have hcc : Continuous c := continuous_clampI ustar
  have hcmem : ∀ v, c v ∈ Icc (0 : ℝ) ustar := clampI_mem hu0
  have hw : Continuous (fun v : ℝ => (u - c v) * (1 - c v) ^ (s - 2)) := by
    refine (continuous_const.sub hcc).mul (Continuous.rpow_const (continuous_const.sub hcc) ?_)
    intro v
    left
    have := (hcmem v).2
    linarith
  set Gw : ℝ → Phase d → Pos d :=
    fun v p => ((u - c v) * (1 - c v) ^ (s - 2)) • (E (c v) (Y (c v) p)) with hGw
  have hGw_s : ∀ v, ContDiff ℝ (k : WithTop ℕ∞) (Gw v) := fun v =>
    (((hGJ.1 v).of_le (by exact_mod_cast hk)).const_smul ((u - c v) * (1 - c v) ^ (s - 2)))
  have hGw_c : ∀ j : ℕ, j ≤ k → Continuous (fun p : ℝ × Phase d => iteratedFDeriv ℝ j (Gw p.1) p.2) := by
    intro j hj
    have hjN : j ≤ N := hj.trans hk
    have e : ∀ p : ℝ × Phase d, iteratedFDeriv ℝ j (Gw p.1) p.2 =
        ((u - c p.1) * (1 - c p.1) ^ (s - 2)) • iteratedFDeriv ℝ j (fun y => E (c p.1) (Y (c p.1) y)) p.2 := by
      intro p
      exact iteratedFDeriv_const_smul_apply' ((hGJ.1 p.1).of_le (by exact_mod_cast hjN)).contDiffAt
    refine Continuous.congr ?_ (fun p => (e p).symm)
    exact (hw.comp continuous_fst).smul (hGJ.2 j hjN)
  obtain ⟨hcd, heq⟩ := iteratedFDeriv_integral_param_fin (E := Phase d) 0 u k hGw_s hGw_c
  -- identify `Zfun Y u` with `λ • ∫ Gw`
  have hI : ∀ p : Phase d, ∫ v in (0 : ℝ)..u, Gw v p =
      ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p)) := by
    intro p
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le hu.1] at hv
    have hvm : v ∈ Icc (0 : ℝ) ustar := ⟨hv.1, hv.2.trans hu.2⟩
    simp only [hGw, hc, clampI_of_mem hvm]
    exact (smul_smul _ _ _).symm
  have hZ : Zfun Y u = fun p => lam • ∫ v in (0 : ℝ)..u, Gw v p := by
    funext p
    simp only [Zfun]
    rw [hI p, hIE p u hu]
    abel
  rw [hZ, iteratedFDeriv_const_smul_apply' hcd.contDiffAt, congrFun heq q]
  congr 1
  refine intervalIntegral.integral_congr (fun v hv => ?_)
  rw [uIcc_of_le hu.1] at hv
  have hvm : v ∈ Icc (0 : ℝ) ustar := ⟨hv.1, hv.2.trans hu.2⟩
  have e : iteratedFDeriv ℝ k (Gw v) q = ((u - c v) * (1 - c v) ^ (s - 2)) •
      iteratedFDeriv ℝ k (fun y => E (c v) (Y (c v) y)) q :=
    iteratedFDeriv_const_smul_apply' (((hGJ.1 v).of_le (by exact_mod_cast hk)).contDiffAt)
  simp only [hc, clampI_of_mem hvm] at e ⊢
  exact e

end KineticRiesz.Impl.LaneZ.Packet
