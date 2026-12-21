module

public import KineticRiesz.Impl.LaneZ.Packet.FdBFin
public import KineticRiesz.Impl.LaneZ.Packet.ParamIntFin
public import KineticRiesz.Impl.LaneZ.Packet.YSmallCkDeriv
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# lem:packet S-D2 (`ysmall_Ck`), file 4: the absorption step and the induction on `k` (lane Z, Sonnet 5.5)

Source: l.7355-7372. With `b_k := sup_{u ≤ u*} |D^k(Y_u - ξ - u w)|` (here the supremum is taken over `u` at each fixed phase `q`; it is finite
by the a-priori bound below, so no uniform finiteness hypothesis is needed) the integral equation and Faà di Bruno affine in the top order
give `b_k ≤ A_k (3^k + b_k)`, `A_k = |λ| #OFP(k) M/(s-δ)`, hence `b_k ≤ 2·3^k A_k` once `A_k ≤ 1/2`.

* `Ck_step`: the order-`k` bound from the bounds of orders `1 ≤ i < k` (`≤ 1` each);
* `Ck_all`: strong induction on `k`, `1 ≤ k ≤ N`.

Plan: Workers/H/notes/P12_P16_SPLIT.txt, S-D2. No frozen statement; internal helpers.
-/

set_option autoImplicit false

public section

open MeasureTheory intervalIntegral Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneN.Packet

namespace KineticRiesz.Impl.LaneZ.Packet

variable {d : ℕ}

/-- The number of ordered finite partitions of `{0..k-1}` (Faà di Bruno constant). -/
noncomputable abbrev ofpCard (k : ℕ) : ℝ := (Fintype.card (OrderedFinpartition k) : ℝ)

theorem ofpCard_nonneg (k : ℕ) : 0 ≤ ofpCard k := Nat.cast_nonneg _

/-- `M ≥ 0` is forced by the order-zero bound of `E_0` (when `u* ≥ 0`). -/
theorem M_nonneg_of {N : ℕ} {δ M ustar : ℝ} (hu0 : 0 ≤ ustar) {E : ℝ → Pos d → Pos d}
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, CkB N (M * (1 - v) ^ (-δ)) (E v)) : 0 ≤ M := by
  have h0 := (hE 0 ⟨le_rfl, hu0⟩).2 0 (Nat.zero_le _) 0
  rw [norm_iteratedFDeriv_zero] at h0
  simpa using (norm_nonneg _).trans h0

/-- **The absorption step.** Orders `1 ≤ i < k` of `Y_u - ξ - u w` bounded by `1` give, for `A_k ≤ 1/2`, the order-`k` bound `2·3^k A_k`. -/
theorem Ck_step {N : ℕ} {s δ M lam ustar : ℝ} (hδ : δ < s) (hu0 : 0 ≤ ustar) (hu1 : ustar < 1)
    (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, CkB N (M * (1 - v) ^ (-δ)) (E v))
    (hEc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Pos d))))
    (hYs : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ (N : WithTop ℕ∞) (Y v))
    (hYc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Phase d))))
    (hIE : ∀ p : Phase d, ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u p = p.1 + u • p.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hlow : ∀ i, 1 ≤ i → i < k → ∀ u ∈ Icc (0 : ℝ) ustar, ∀ q : Phase d,
      ‖iteratedFDeriv ℝ i (Zfun Y u) q‖ ≤ 1)
    (hsmall : |lam| * (ofpCard k * M / (s - δ)) ≤ 1 / 2) :
    ∀ u ∈ Icc (0 : ℝ) ustar, ∀ q : Phase d,
      ‖iteratedFDeriv ℝ k (Zfun Y u) q‖ ≤ 2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) := by
  intro u0 hu0' q
  have hκ : 0 < s - δ := by linarith
  have hM : 0 ≤ M := M_nonneg_of hu0 hE
  set A : ℝ := |lam| * (ofpCard k * M / (s - δ)) with hA
  have h3k : (3 : ℝ) ≤ 3 ^ k := by
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk1
  -- the key estimate: a bound `b` on the top excess gives a bound on every `φ u`
  have key : ∀ b : ℝ, 0 ≤ b → (∀ v ∈ Icc (0 : ℝ) ustar, ‖iteratedFDeriv ℝ k (Y v) q‖ ≤ 3 ^ k + b) →
      ∀ u ∈ Icc (0 : ℝ) ustar, ‖iteratedFDeriv ℝ k (Zfun Y u) q‖ ≤ A * (3 ^ k + b) := by
    intro b hb hYk u hu
    have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
    rw [Z_deriv_formula hu0 hu1 E Y (fun v hv => (hE v hv).1) hEc hYs hYc hIE hu hkN q, norm_smul,
      Real.norm_eq_abs]
    have hT : ∀ v ∈ Icc (0 : ℝ) u,
        ‖iteratedFDeriv ℝ k (fun p => E v (Y v p)) q‖ ≤
          (ofpCard k * M * (3 ^ k + b)) * (1 - v) ^ (-δ) := by
      intro v hv
      have hvm : v ∈ Icc (0 : ℝ) ustar := ⟨hv.1, hv.2.trans hu.2⟩
      have hv1 : v ≤ 1 := (hvm.2.trans hu1.le)
      have hCv : 0 ≤ M * (1 - v) ^ (-δ) :=
        mul_nonneg hM (Real.rpow_nonneg (by linarith [hvm.2]) _)
      have hg : ContDiff ℝ (k : WithTop ℕ∞) (E v) := ((hE v hvm).1).of_le (by exact_mod_cast hkN)
      have hf : ContDiff ℝ (k : WithTop ℕ∞) (Y v) := (hYs v hvm).of_le (by exact_mod_cast hkN)
      have := norm_iteratedFDeriv_comp_le_top_fin hg hf hk1 q (C := M * (1 - v) ^ (-δ)) (D := 3) (h' := b)
        hCv (by norm_num) hb
        (fun j hj => (hE v hvm).2 j (hj.trans hkN) _)
        (fun l hl1 hlk => by
          have hl := norm_iteratedFDeriv_Y_le hvm.1 hv1 hl1
            ((hYs v hvm).of_le (by exact_mod_cast (hlk.le.trans hkN))) q
          have h1 := hlow l hl1 hlk v hvm q
          have h3l : (3 : ℝ) ≤ 3 ^ l := by
            calc (3 : ℝ) = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ l := pow_le_pow_right₀ (by norm_num) hl1
          linarith)
        (hYk v hvm)
      refine this.trans (le_of_eq ?_)
      unfold ofpCard
      ring
    have hI := norm_weighted_integral_le hδ hu.1 hu1' (s := s)
      (fun v => iteratedFDeriv ℝ k (fun p => E v (Y v p)) q) hT
    calc |lam| * ‖∫ v in (0 : ℝ)..u, ((u - v) * (1 - v) ^ (s - 2)) •
            iteratedFDeriv ℝ k (fun p => E v (Y v p)) q‖
        ≤ |lam| * ((ofpCard k * M * (3 ^ k + b)) / (s - δ)) :=
          mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ = A * (3 ^ k + b) := by rw [hA]; ring
  -- a priori finiteness at the fixed phase `q`
  have hcont : ContinuousOn (fun v : ℝ => iteratedFDeriv ℝ k (Y v) q) (Icc (0 : ℝ) ustar) :=
    (hYc k hkN).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun v hv => ⟨hv, mem_univ _⟩)
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ustar)).exists_bound_of_continuousOn hcont
  set S : Set ℝ := (fun u => ‖iteratedFDeriv ℝ k (Zfun Y u) q‖) '' Icc (0 : ℝ) ustar with hS
  have hne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, hu0⟩, rfl⟩⟩
  have hbdd : BddAbove S := by
    refine ⟨A * (3 ^ k + max C0 0), ?_⟩
    rintro x ⟨u, hu, rfl⟩
    refine key (max C0 0) (le_max_right _ _) (fun v hv => ?_) u hu
    have := hC0 v hv
    have h2 : C0 ≤ max C0 0 := le_max_left _ _
    have h4 : 0 ≤ (3 : ℝ) ^ k := by positivity
    linarith
  set b : ℝ := sSup S with hb
  have hle : ∀ u ∈ Icc (0 : ℝ) ustar, ‖iteratedFDeriv ℝ k (Zfun Y u) q‖ ≤ b := fun u hu =>
    le_csSup hbdd ⟨u, hu, rfl⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hle 0 ⟨le_rfl, hu0⟩)
  have hYk : ∀ v ∈ Icc (0 : ℝ) ustar, ‖iteratedFDeriv ℝ k (Y v) q‖ ≤ 3 ^ k + b := by
    intro v hv
    have hv1 : v ≤ 1 := (hv.2.trans hu1.le)
    have := norm_iteratedFDeriv_Y_le hv.1 hv1 hk1 (hYs v hv |>.of_le (by exact_mod_cast hkN)) q
    linarith [hle v hv]
  have hbA : b ≤ A * (3 ^ k + b) := csSup_le hne (by
    rintro x ⟨u, hu, rfl⟩
    exact key b hb0 hYk u hu)
  have hAb : A * b ≤ 1 / 2 * b := mul_le_mul_of_nonneg_right hsmall hb0
  have hb2 : b ≤ 2 * 3 ^ k * A := by nlinarith
  exact (hle u0 hu0').trans hb2

/-- **Induction on `k`.**  If `2·3^k A_k ≤ 1` for `1 ≤ k ≤ N`, every order `1 ≤ k ≤ N` of `Y_u - ξ - u w` is bounded by `2·3^k A_k`. -/
theorem Ck_all {N : ℕ} {s δ M lam ustar : ℝ} (hδ : δ < s) (hu0 : 0 ≤ ustar) (hu1 : ustar < 1)
    (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, CkB N (M * (1 - v) ^ (-δ)) (E v))
    (hEc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Pos d))))
    (hYs : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ (N : WithTop ℕ∞) (Y v))
    (hYc : ∀ j : ℕ, j ≤ N → ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2)
      (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Phase d))))
    (hIE : ∀ p : Phase d, ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u p = p.1 + u • p.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p)))
    (hsmall : ∀ k, 1 ≤ k → k ≤ N → 2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ u ∈ Icc (0 : ℝ) ustar, ∀ q : Phase d,
      ‖iteratedFDeriv ℝ k (Zfun Y u) q‖ ≤ 2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) := by
  have hκ : 0 < s - δ := by linarith
  have hM : 0 ≤ M := M_nonneg_of hu0 hE
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkN
    have hAnn : 0 ≤ |lam| * (ofpCard k * M / (s - δ)) :=
      mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (ofpCard_nonneg k) hM) hκ.le)
    have h3k : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    refine Ck_step hδ hu0 hu1 E Y hE hEc hYs hYc hIE k hk1 hkN ?_ ?_
    · intro i hi1 hik u hu q
      exact (ih i hik hi1 (by omega) u hu q).trans (hsmall i hi1 (by omega))
    · have := hsmall k hk1 hkN
      nlinarith

end KineticRiesz.Impl.LaneZ.Packet
