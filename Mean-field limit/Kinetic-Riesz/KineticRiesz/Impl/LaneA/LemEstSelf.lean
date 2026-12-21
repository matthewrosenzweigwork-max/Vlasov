module

public import KineticRiesz.Impl.LaneA.ThClassSelf
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
public import KineticRiesz.Frozen.LaneF.PowersCond
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# lem:est LE-6 (author A): eq:self along the grid family (source l.3916-3951, 3896-3903)

`‖S_i‖_{C^k} ≲ ε_n² = (1 + log m) m^{(s-q)_+} / n → 0` on a compact set with all radii `≥ δ` (`q > 0`),
uniformly in the grid index `i`, and `S_i = 0` for `q = 0`.

- The pairing and lattice count are A's staged TC-1 `ThClass.selfForce_iteratedFDeriv_le`
  (`‖D^k S‖ ≤ C N⁻¹ (1 + log M) M^{s + max(q-s,0)}` for sides `≤ M`), reused unchanged.
- Along `IsGridFamily`: all sides are `≤ ⌈4 n^β⌉₊` and `N ≥ (n/2)(n^β/2)^q` eventually (A's staged
  `ThClassFbGrowth.side_bounds_ev`, `side_le_of_clause`, `tendsto_nG`).
- `PowersCond` gives `β (s-q)_+ < 1`, so the rate `(1 + log n) n^{β(s-q)_+ - 1} → 0` (`tendsto_selfRate`).

F's draft SelfPair (bcdebe41, never passing, re-gated by A: probes/le6/SelfPair_F_bcdebe41.regate.attempt1.log rc=1)
is superseded by the staged TC-1 pairing and is not used.
-/

set_option autoImplicit false

public section

open Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstSelf

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

/-- For `q = 0` the self-force vanishes (`G_i ∖ {0} = ∅`). -/
theorem selfForce_eq_zero_of_q_eq_zero (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (h0 : q = 0) (N : ℕ)
    (side : Fin q → ℕ) : selfForce s q hq N side = 0 := by
  subst h0
  funext x
  simp only [selfForce, Pi.zero_apply]
  rw [Finset.filter_false_of_mem (fun α _ h => by obtain ⟨ℓ, _⟩ := h; exact ℓ.elim0),
    Finset.sum_empty, smul_zero]

/-- The rate function `(1 + log(5x^β)) (5x^β)^a / ((x/2)(x^β/2)^q)`. -/
@[expose] noncomputable def selfRate (β a : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  (1 + Real.log (5 * x ^ β)) * (5 * x ^ β) ^ a / ((x / 2) * (x ^ β / 2) ^ q)

/-- `selfRate → 0` when `β (a - q) < 1`. -/
theorem tendsto_selfRate {β a : ℝ} (q : ℕ) (ha : β * (a - q) < 1) :
    Tendsto (selfRate β a q) atTop (𝓝 0) := by
  set γ : ℝ := 1 - β * (a - q) with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set c : ℝ := 2 ^ (q + 1) * (5 : ℝ) ^ a with hc
  have h1 : Tendsto (fun x : ℝ => x ^ (-γ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hγ0
  have h2 : Tendsto (fun x : ℝ => Real.log x * x ^ (-γ)) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop hγ0).tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]
  have hlim : Tendsto (fun x : ℝ => c * ((1 + Real.log 5) * x ^ (-γ) + β * (Real.log x * x ^ (-γ))))
      atTop (𝓝 (c * ((1 + Real.log 5) * 0 + β * 0))) :=
    ((h1.const_mul _).add (h2.const_mul _)).const_mul _
  rw [show c * ((1 + Real.log 5) * 0 + β * 0) = 0 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hx _
  have hlog : Real.log (5 * x ^ β) = Real.log 5 + β * Real.log x := by
    rw [Real.log_mul (by norm_num) hxb.ne', Real.log_rpow hx]
  have hpow : (5 * x ^ β) ^ a = (5 : ℝ) ^ a * x ^ (β * a) := by
    rw [Real.mul_rpow (by norm_num) hxb.le, ← Real.rpow_mul hx.le]
  have hq : (x ^ β / 2) ^ q = x ^ (β * q) / 2 ^ q := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have hsplit : x ^ (β * a) = x ^ (-γ) * (x * x ^ (β * q)) := by
    rw [show x * x ^ (β * q) = x ^ (1 + β * q) by rw [Real.rpow_add hx, Real.rpow_one],
      ← Real.rpow_add hx]
    congr 1; rw [hγ]; ring
  have hxq : 0 < x ^ (β * q) := Real.rpow_pos_of_pos hx _
  unfold selfRate
  rw [hlog, hpow, hq, hsplit, hc, pow_succ]
  field_simp
  ring

/-- **LE-6 (eq:self along the grid family).** For the grid data of `lem_est` (`hgrid`), on a compact
set with all radii `≥ δ`, `‖D^k S_i‖ ≤ e N` for every grid `i`, eventually in `N`, with `e N → 0`. -/
theorem lemEst_self (q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (p : ℕ) (eo : ℝ)
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond p q s eo β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ i : Fin (nG N), ∀ x ∈ K,
      (∀ l, δ ≤ planeRadius q hq l x) →
        ‖iteratedFDeriv ℝ k (selfForce s q hq N (side N i)) x‖ ≤ e N := by
  rcases Nat.eq_zero_or_pos q with h0 | hq0
  · refine ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun N i x _ _ => ?_⟩
    rw [selfForce_eq_zero_of_q_eq_zero s q hq h0 N (side N i), iteratedFDeriv_zero]
    simp
  obtain ⟨hP, m, hG⟩ := hgrid hq0
  obtain ⟨hβ, -, hη1, hlam0, hlamβ, -, -, -, -, -, -, hrate, -⟩ := hP
  set a : ℝ := s + max ((q : ℝ) - s) 0 with ha_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith [le_max_right ((q : ℝ) - s) 0]
  have haq : β * (a - q) < 1 := by
    have : a - q = max (s - (q : ℝ)) 0 := by
      rw [ha_def]
      rcases le_total s q with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [this]; exact hrate
  obtain ⟨C, hC0, hbd⟩ := ThClass.selfForce_iteratedFDeriv_le q hq hq0 s hs0 K hK δ hδ k
  have hn := ThClassFbGrowth.tendsto_nG hG hβ hlam0
  refine ⟨fun N => C * selfRate β a q (nG N), ?_, ?_⟩
  · simpa using ((tendsto_selfRate q haq).comp hn).const_mul C
  obtain ⟨C', hev⟩ := hG.2
  set C₁ : ℝ := |C'| with hC₁
  have hC₁0 : 0 ≤ C₁ := abs_nonneg _
  -- thresholds on `x = n`
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  have hx2 : ∀ᶠ x : ℝ in atTop, 3 * (C₁ + 1) ≤ x ^ (β / 2) :=
    (tendsto_rpow_atTop (by linarith : 0 < β / 2)).eventually (eventually_ge_atTop _)
  have hx3 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 - η)) ≤ 1 / (2 * (C₁ + 1)) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - η)).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [hev, ThClassFbGrowth.side_bounds_ev hG, hn.eventually (hx1.and (hx2.and hx3))]
    with N hN hm hx i x hxK hxδ
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hpos, hsum, spec, exc, -, hexc, -, hord, hsp, hex⟩ := hN
  set n : ℝ := (nG N : ℝ) with hn_def
  have hn0 : 0 < n := by linarith
  have hnb : 0 < n ^ β := Real.rpow_pos_of_pos hn0 _
  have hnb1 : 1 ≤ n ^ β := Real.one_le_rpow hx1 hβ.le
  have hh : n ^ β = n ^ (β / 2) * n ^ (β / 2) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hh0 : 0 ≤ n ^ (β / 2) := (Real.rpow_pos_of_pos hn0 _).le
  -- sides are at most `M = ⌈4 n^β⌉₊`
  set M : ℕ := ⌈4 * n ^ β⌉₊ with hM_def
  have hMle : (M : ℝ) ≤ 5 * n ^ β := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * n ^ β by positivity)
    rw [← hM_def] at this; linarith
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hMpos
    exact_mod_cast this
  have hside : ∀ j ℓ, side N j ℓ ≤ M := by
    intro j ℓ
    have h1 := ThClassFbGrowth.side_le_of_clause spec exc hord hsp hex j ℓ
    have hsq : Real.sqrt (m N) ≤ 2 * n ^ (β / 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [hm.2]
    have hlam : n ^ lam ≤ n ^ (β / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hlamβ
    have h2 : (side N j ℓ : ℝ) ≤ 4 * n ^ β := by
      have e1 := mul_le_mul_of_nonneg_left hsq hC₁0
      have e2 := mul_le_mul_of_nonneg_left hlam hC₁0
      nlinarith [hm.2]
    have h3 : (side N j ℓ : ℝ) ≤ M := h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hb := hbd N (side N i) M (hpos i) (hside i) x hxK hxδ
  -- lower bound on `N`
  have hexc' : (exc.card : ℝ) ≤ n / 2 := by
    have h2 : n ^ η = n * n ^ (-(1 - η)) := by
      conv_lhs => rw [show η = 1 + -(1 - η) by ring]
      rw [Real.rpow_add hn0, Real.rpow_one]
    have h3 : C' * n ^ η ≤ C₁ * n ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos hn0 _).le
    have h4 : C₁ * (n * n ^ (-(1 - η))) ≤ C₁ * (n * (1 / (2 * (C₁ + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx3 hn0.le) hC₁0
    have h5 : C₁ * (n * (1 / (2 * (C₁ + 1)))) ≤ n / 2 := by
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [h2] at h3 hexc
    linarith
  have hcard : (exc.card : ℝ) ≤ n := by linarith
  have hmq : (n ^ β / 2) ^ q ≤ (m N : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hm.1 q
  have hNlow : (n / 2) * (n ^ β / 2) ^ q ≤ (N : ℝ) := by
    have hcast : (N : ℝ) = ∑ j, ∏ ℓ, (side N j ℓ : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsum
      push_cast at h
      exact h.symm
    rw [hcast]
    calc (n / 2) * (n ^ β / 2) ^ q ≤ ((Finset.univ \ exc).card : ℝ) * (m N : ℝ) ^ q := by
          refine mul_le_mul ?_ hmq (by positivity) (Nat.cast_nonneg _)
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub ((Nat.cast_le (α := ℝ)).1 hcard)]
          rw [← hn_def]; linarith
      _ = ∑ j ∈ Finset.univ \ exc, ∏ ℓ, (side N j ℓ : ℝ) := by
          rw [Finset.sum_congr rfl (fun j hj => ?_), Finset.sum_const, nsmul_eq_mul]
          rw [Finset.prod_congr rfl (fun ℓ _ => by rw [hord j (Finset.mem_sdiff.1 hj).2 ℓ]),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ j, ∏ ℓ, (side N j ℓ : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun j _ _ => Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg _)
  have hD : 0 < (n / 2) * (n ^ β / 2) ^ q := by positivity
  have hNinv : (N : ℝ)⁻¹ ≤ ((n / 2) * (n ^ β / 2) ^ q)⁻¹ := inv_anti₀ hD hNlow
  have hlogM : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
  have hlog : 1 + Real.log M ≤ 1 + Real.log (5 * n ^ β) := by
    linarith [Real.log_le_log hMpos hMle]
  have hpowM : (M : ℝ) ^ a ≤ (5 * n ^ β) ^ a := Real.rpow_le_rpow hMpos.le hMle ha0
  have hMa : 0 ≤ (M : ℝ) ^ a := Real.rpow_nonneg hMpos.le _
  refine hb.trans ?_
  show C * (N : ℝ)⁻¹ * (1 + Real.log M) * (M : ℝ) ^ a ≤ C * selfRate β a q n
  unfold selfRate
  calc C * (N : ℝ)⁻¹ * (1 + Real.log M) * (M : ℝ) ^ a
      ≤ C * ((n / 2) * (n ^ β / 2) ^ q)⁻¹ * (1 + Real.log (5 * n ^ β)) * (5 * n ^ β) ^ a := by
        have e1 : C * (N : ℝ)⁻¹ ≤ C * ((n / 2) * (n ^ β / 2) ^ q)⁻¹ :=
          mul_le_mul_of_nonneg_left hNinv hC0
        have e0 : 0 ≤ C * ((n / 2) * (n ^ β / 2) ^ q)⁻¹ := mul_nonneg hC0 (inv_nonneg.2 hD.le)
        have e2 := mul_le_mul e1 hlog hlogM e0
        exact mul_le_mul e2 hpowM hMa (mul_nonneg e0 (hlogM.trans hlog))
    _ = C * ((1 + Real.log (5 * n ^ β)) * (5 * n ^ β) ^ a / ((n / 2) * (n ^ β / 2) ^ q)) := by
        rw [div_eq_mul_inv]; ring

end KineticRiesz.Impl.LaneA.LemEstSelf
