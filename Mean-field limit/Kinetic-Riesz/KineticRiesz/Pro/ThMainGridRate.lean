module

public import KineticRiesz.Pro.ThMainTrunc
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Pro.ClassLaw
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

open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.LemEstSelf
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassSubmult
variable {β η lam A A' A'' θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

/-- The numerical part of Lane A's LemEstSelf.lemEst_self, extracted here
for a positive potential in place of a vector-valued self force. -/
theorem grid_rate (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side) (hs : 0 < s) {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∃ M : ℕ,
      (∀ i l, 0 < side N i l) ∧ (∀ i l, side N i l ≤ M) ∧
      C * (N:ℝ)⁻¹ * (1 + Real.log M) * (M:ℝ)^(s+max ((q:ℝ)-s) 0) ≤ e N := by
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
    with N hN hm hx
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
  refine ⟨M, hpos, hside, ?_⟩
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


#print axioms grid_rate

