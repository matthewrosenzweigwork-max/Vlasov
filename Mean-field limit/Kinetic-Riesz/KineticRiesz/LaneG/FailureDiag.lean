module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Data.Nat.Find
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne

/-!
# th:failure, F20-main (b), (f): diagonal choice and indexing

(b) Source l.6366-6367 ("We take limits first with the restrictions fixed", then diagonalise). From
`∀ k, ∀ᶠ j, ∀ᶠ n, A k j n` we choose `κ n → ∞` and `j n` with `A (κ n) (j n) n` eventually.
(f) The index `m * (n + 1) - 1 + 1` of the C9 conjunct, and merging the multiples `N = m n` with the
remaining `N` (product laws) into one limit over all `N`.

Proof-internal helpers; unconditional; Mathlib only (plus the frozen definition `expectFirstAtOne`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Filter Topology Set KineticRiesz KineticRiesz.LaneG MeasureTheory

/-- Level function of a strictly increasing threshold sequence. -/
theorem exists_level (T : ℕ → ℕ) (hT : StrictMono T) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ n, T 0 ≤ n → T (κ n) ≤ n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun k => T k ≤ n) n, ?_, fun n hn => ?_⟩
  · refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (T K)] with n hn
    exact Nat.le_findGreatest ((hT.id_le K).trans hn) hn
  · exact Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n) hn

/-- Diagonal choice (b). -/
theorem exists_diag {A : ℕ → ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ j in atTop, ∀ᶠ n in atTop, A k j n) :
    ∃ κ jj : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, A (κ n) (jj n) n := by
  -- one `j` per level
  have hj : ∀ k, ∃ j, ∃ n₀, ∀ n, n₀ ≤ n → A k j n := fun k => by
    obtain ⟨j, hj⟩ := (h k).exists
    exact ⟨j, eventually_atTop.1 hj⟩
  choose J N₀ hN₀ using hj
  -- strictly increasing thresholds
  let T : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) (N₀ 0) (fun k t => max t (N₀ (k + 1)) + 1) k
  have hT0 : T 0 = N₀ 0 := rfl
  have hTs : ∀ k, T (k + 1) = max (T k) (N₀ (k + 1)) + 1 := fun k => rfl
  have hTN : ∀ k, N₀ k ≤ T k := by
    intro k; cases k with
    | zero => exact le_of_eq hT0.symm
    | succ k => rw [hTs]; omega
  have hTmono : StrictMono T := strictMono_nat_of_lt_succ fun k => by rw [hTs]; omega
  obtain ⟨κ, hκ, hκT⟩ := exists_level T hTmono
  refine ⟨κ, fun n => J (κ n), hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (T 0)] with n hn
  exact hN₀ _ _ ((hTN _).trans (hκT n hn))

/-- (b), used form: also every fixed level holds eventually along the diagonal when `A` is monotone. -/
theorem eventually_diag_of_mono {A : ℕ → ℕ → ℕ → Prop}
    (hmono : ∀ k k' j n, k ≤ k' → A k' j n → A k j n) {κ jj : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hA : ∀ᶠ n in atTop, A (κ n) (jj n) n) (k : ℕ) :
    ∀ᶠ n in atTop, A k (jj n) n := by
  filter_upwards [hA, hκ.eventually_ge_atTop k] with n h1 h2
  exact hmono _ _ _ _ h2 h1

/-- Splitting a limit along a predicate on the index. -/
theorem tendsto_of_split {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X} (p : ℕ → Prop)
    (h1 : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, p n → u n ∈ U)
    (h2 : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ¬ p n → u n ∈ U) : Tendsto u atTop (𝓝 x) := by
  intro U hU
  have : ∀ᶠ n in atTop, u n ∈ U := by
    filter_upwards [h1 U hU, h2 U hU] with n a b
    by_cases hp : p n
    · exact a hp
    · exact b hp
  exact this

/-- A property eventually true at `m * n` holds eventually at every multiple of `m`. -/
theorem eventually_dvd_of_mul {m : ℕ} (hm : 0 < m) {R : ℕ → Prop}
    (h : ∀ᶠ n in atTop, R (m * n)) : ∀ᶠ N in atTop, m ∣ N → R N := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (m * n₀)] with N hN hdvd
  obtain ⟨n, rfl⟩ := hdvd
  refine hn₀ n ?_
  by_contra hlt
  exact absurd hN (not_le.2 (Nat.mul_lt_mul_of_pos_left (not_le.1 hlt) hm))

/-- Shift of the index (`N = k + n`). -/
theorem eventually_add_of_eventually {k : ℕ} {R : ℕ → Prop} (h : ∀ᶠ N in atTop, R N) :
    ∀ᶠ n in atTop, R (k + n) :=
  (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.add_le_add_left h k)
    (fun b => ⟨b, Nat.le_add_left b k⟩)).eventually h

/-- (f) The C9 index `M + 1 = N`: `expectFirstAtOne` read at particle `0` of `Q N`. -/
theorem expectFirstAtOne_index {d : ℕ} (s : ℝ) (φ : Pos d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) {M N : ℕ} (e : M + 1 = N) :
    expectFirstAtOne s φ (Q (M + 1)) =
      ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) ⟨0, by omega⟩).1 ∂(Q N) := by
  subst e; rfl

/-- (f) The C9 index of th:failure: `m * (n + 1) - 1 + 1 = m * (n + 1)`. -/
theorem c9_index {m : ℕ} (hm : 0 < m) (n : ℕ) : m * (n + 1) - 1 + 1 = m * (n + 1) := by
  have : 1 ≤ m * (n + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (Nat.succ_ne_zero n))
  omega

end KineticRiesz.Impl.LaneG.Failure
