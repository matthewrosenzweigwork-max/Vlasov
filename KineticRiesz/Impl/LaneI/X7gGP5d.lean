module

public import KineticRiesz.Impl.LaneK.X7gGP5c
public import KineticRiesz.Impl.LaneD.X7gConc
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# X7g node GP.5, helper H-d: stopping subintervals and the envelope (source l.8811-8817, l.8862-8868)

Abstract, flow-free form. `V u z` is the velocity of label `z` at time `u`, `w z` its initial velocity. The function
`φ_s(u) = sup_z ‖V u z - V s z‖` is Lipschitz in `u`; stopping at the first time it reaches `1` gives
subintervals on which every label moves by at most `1`. Completed subintervals are counted with the per-step
bound and concavity (`globalP_concavity`), and the number of subintervals is at most `2 C₁ L + 2 + p`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gGP5d

open Set

variable {ι E : Type*} [NormedAddCommGroup E]

/-- `φ_s(u) = sup_z ‖V u z - V s z‖`. -/
noncomputable def phi (V : ℝ → ι → E) (s u : ℝ) : ℝ := ⨆ z, ‖V u z - V s z‖

theorem phi_self [Nonempty ι] (V : ℝ → ι → E) (s : ℝ) : phi V s s = 0 := by
  simp [phi]

theorem phi_le [Nonempty ι] {V : ℝ → ι → E} {s u c : ℝ} (h : ∀ z, ‖V u z - V s z‖ ≤ c) :
    phi V s u ≤ c :=
  ciSup_le h

theorem le_phi {V : ℝ → ι → E} {s u : ℝ} (hb : BddAbove (range fun z => ‖V u z - V s z‖)) (z : ι) :
    ‖V u z - V s z‖ ≤ phi V s u :=
  le_ciSup hb z

theorem bddAbove_phi {V : ℝ → ι → E} {a b' G : ℝ}
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|)
    {s u : ℝ} (hs : s ∈ Icc a b') (hu : u ∈ Icc a b') :
    BddAbove (range fun z => ‖V u z - V s z‖) :=
  ⟨G * |u - s|, by
    rintro _ ⟨z, rfl⟩
    exact hG z u hu s hs⟩

theorem phi_lip [Nonempty ι] {V : ℝ → ι → E} {a b' G : ℝ}
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|)
    {s : ℝ} (hs : s ∈ Icc a b') {u u' : ℝ} (hu : u ∈ Icc a b') (hu' : u' ∈ Icc a b') :
    phi V s u ≤ phi V s u' + G * |u - u'| := by
  refine phi_le fun z => ?_
  have h1 := le_phi (bddAbove_phi hG hs hu') z
  have h2 := hG z u hu u' hu'
  calc ‖V u z - V s z‖ = ‖(V u z - V u' z) + (V u' z - V s z)‖ := by congr 1; abel
    _ ≤ ‖V u z - V u' z‖ + ‖V u' z - V s z‖ := norm_add_le _ _
    _ ≤ phi V s u' + G * |u - u'| := by linarith

theorem continuousOn_phi [Nonempty ι] {V : ℝ → ι → E} {a b' G : ℝ}
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|)
    {s : ℝ} (hs : s ∈ Icc a b') : ContinuousOn (phi V s) (Icc a b') := by
  refine (LipschitzOnWith.of_dist_le' (K := G) fun u hu u' hu' => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h1 := phi_lip hG hs hu hu'
  have h2 := phi_lip hG hs hu' hu
  rw [abs_sub_comm u' u] at h2
  constructor <;> linarith

/-- The stopping map: from every start `s ∈ [a, b']`, the first time `φ_s` reaches `1`, or `b'`. -/
theorem exists_stop [Nonempty ι] {V : ℝ → ι → E} {a b' G : ℝ} (hab : a ≤ b')
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|) :
    ∃ τ : ℝ → ℝ, ∀ s ∈ Icc a b', τ s ∈ Icc s b' ∧ (∀ t ∈ Icc s (τ s), phi V s t ≤ 1) ∧
      (phi V s (τ s) < 1 → τ s = b') := by
  have h : ∀ s : ℝ, ∃ τ : ℝ, s ∈ Icc a b' → (τ ∈ Icc s b' ∧ (∀ t ∈ Icc s τ, phi V s t ≤ 1) ∧
      (phi V s τ < 1 → τ = b')) := by
    intro s
    by_cases hs : s ∈ Icc a b'
    · obtain ⟨τ, hτ, -, h2, -, h4⟩ := KineticRiesz.Impl.LaneK.X7gGP5c.first_hit hs.2
        ((continuousOn_phi hG hs).mono (Icc_subset_Icc hs.1 le_rfl)) (phi_self V s)
      exact ⟨τ, fun _ => ⟨hτ, h2, h4⟩⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩

/-- The stopping sequence `t₀ = a`, `t_{n+1} = τ(t_n)`. -/
theorem exists_seq [Nonempty ι] {V : ℝ → ι → E} {a b' G : ℝ} (hab : a ≤ b')
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|) :
    ∃ t : ℕ → ℝ, t 0 = a ∧ (∀ n, t n ∈ Icc a b') ∧ (∀ n, t n ≤ t (n + 1)) ∧
      (∀ n, ∀ u ∈ Icc (t n) (t (n + 1)), phi V (t n) u ≤ 1) ∧
      (∀ n, phi V (t n) (t (n + 1)) < 1 → t (n + 1) = b') := by
  obtain ⟨τ, hτ⟩ := exists_stop (V := V) hab hG
  obtain ⟨t, ht0, htsucc⟩ : ∃ t : ℕ → ℝ, t 0 = a ∧ ∀ n, t (n + 1) = τ (t n) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℝ) a (fun _ x => τ x) n, rfl, fun n => rfl⟩
  have hmem : ∀ n, t n ∈ Icc a b' := by
    intro n
    induction n with
    | zero => rw [ht0]; exact ⟨le_rfl, hab⟩
    | succ n ih =>
      rw [htsucc]
      exact ⟨ih.1.trans (hτ _ ih).1.1, (hτ _ ih).1.2⟩
  refine ⟨t, ht0, hmem, fun n => ?_, fun n u hu => ?_, fun n hn => ?_⟩
  · rw [htsucc]; exact (hτ _ (hmem n)).1.1
  · rw [htsucc] at hu; exact (hτ _ (hmem n)).2.1 u hu
  · rw [htsucc] at hn ⊢; exact (hτ _ (hmem n)).2.2 hn

/-- **H-d (stopping envelope).** If every completed stopping step obeys the per-step bound, the velocity
increment on `[a, b']` is at most `3 + 2 C₁ L + 2 p`, when `C₁ L^σ ≤ 1/2` and `b' - a ≤ L`. -/
theorem stopping_envelope [Nonempty ι] (V : ℝ → ι → E) (w : ι → E) {a b' G σ C₁ L p : ℝ}
    (hab : a ≤ b')
    (hG : ∀ z, ∀ u ∈ Icc a b', ∀ u' ∈ Icc a b', ‖V u z - V u' z‖ ≤ G * |u - u'|)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hC₁ : 0 ≤ C₁) (hL : b' - a ≤ L) (hCL : C₁ * L ^ σ ≤ 1 / 2)
    (hstep : ∀ a₁ Δ A : ℝ, a ≤ a₁ → 0 ≤ Δ → a₁ + Δ ≤ b' → 2 ≤ A →
      (∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖V t z - V a₁ z‖ ≤ 1) → (∀ z, ‖V a₁ z - w z‖ ≤ A - 2) →
      ∀ z, ‖V (a₁ + Δ) z - V a₁ z‖ ≤ C₁ * (Δ + Δ ^ σ * A ^ σ))
    (hp : ∀ z, ‖V a z - w z‖ ≤ p) :
    ∀ u ∈ Icc a b', ∀ z, ‖V u z - w z‖ ≤ 3 + 2 * C₁ * L + 2 * p := by
  obtain ⟨z0⟩ := ‹Nonempty ι›
  have hp0 : 0 ≤ p := (norm_nonneg _).trans (hp z0)
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨t, ht0, htmem, htmono, htle, htend⟩ := exists_seq (V := V) hab hG
  have hstep1 : ∀ n, ∀ u ∈ Icc (t n) (t (n + 1)), ∀ z, ‖V u z - V (t n) z‖ ≤ 1 := fun n u hu z =>
    (le_phi (bddAbove_phi hG (htmem n) ⟨(htmem n).1.trans hu.1, hu.2.trans (htmem (n + 1)).2⟩) z).trans
      (htle n u hu)
  have hchain : ∀ n : ℕ, ∀ z, ‖V (t n) z - V a z‖ ≤ n := by
    intro n
    induction n with
    | zero => intro z; simp [ht0]
    | succ n ih =>
      intro z
      have h1 := hstep1 n (t (n + 1)) ⟨htmono n, le_rfl⟩ z
      calc ‖V (t (n + 1)) z - V a z‖ = ‖(V (t (n + 1)) z - V (t n) z) + (V (t n) z - V a z)‖ := by
            congr 1; abel
        _ ≤ ‖V (t (n + 1)) z - V (t n) z‖ + ‖V (t n) z - V a z‖ := norm_add_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [ih z]
  have henv : ∀ (n : ℕ) z, ‖V (t n) z - w z‖ ≤ p + n := by
    intro n z
    calc ‖V (t n) z - w z‖ = ‖(V (t n) z - V a z) + (V a z - w z)‖ := by congr 1; abel
      _ ≤ ‖V (t n) z - V a z‖ + ‖V a z - w z‖ := norm_add_le _ _
      _ ≤ p + n := by linarith [hchain n z, hp z]
  have hcomp : ∀ n : ℕ, 1 ≤ phi V (t n) (t (n + 1)) →
      1 ≤ C₁ * ((t (n + 1) - t n) + (t (n + 1) - t n) ^ σ * (2 + p + n) ^ σ) := by
    intro n hn
    have hΔ : 0 ≤ t (n + 1) - t n := sub_nonneg.2 (htmono n)
    have hs := hstep (t n) (t (n + 1) - t n) (2 + p + n) (htmem n).1
      hΔ (by rw [add_sub_cancel]; exact (htmem (n + 1)).2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun u hu z => hstep1 n u ⟨hu.1, by rw [add_sub_cancel] at hu; exact hu.2⟩ z)
      (fun z => by have := henv n z; linarith)
    rw [add_sub_cancel] at hs
    exact hn.trans (phi_le hs)
  have hcount : ∀ n : ℕ, (∀ i < n, 1 ≤ phi V (t i) (t (i + 1))) → (n : ℝ) ≤ 2 * C₁ * L + 2 + p := by
    intro n hn
    have hΔ : ∀ i, 0 ≤ t (i + 1) - t i := fun i => sub_nonneg.2 (htmono i)
    have hsum : ∑ i ∈ Finset.range n, (t (i + 1) - t i) = t n - a := by
      rw [Finset.sum_range_sub (fun i => t i), ht0]
    have hsumL : ∑ i ∈ Finset.range n, (t (i + 1) - t i) ≤ L := by
      rw [hsum]; linarith [(htmem n).2]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hA0 : 0 ≤ 2 + p + (n : ℝ) := by linarith
    have hMA : (n : ℝ) ≤ 2 + p + n := by linarith
    have hM : (n : ℝ) ≤ C₁ * ∑ i ∈ Finset.range n,
        ((t (i + 1) - t i) + (2 + p + (n : ℝ)) ^ σ * (t (i + 1) - t i) ^ σ) := by
      calc (n : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range n, C₁ * ((t (i + 1) - t i) +
              (2 + p + (n : ℝ)) ^ σ * (t (i + 1) - t i) ^ σ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < n := Finset.mem_range.1 hi
          refine (hcomp i (hn i hi')).trans ?_
          apply mul_le_mul_of_nonneg_left _ hC₁
          have hiA : (2 + p + (i : ℝ)) ≤ 2 + p + n := by
            have : (i : ℝ) ≤ n := by exact_mod_cast hi'.le
            linarith
          have hpow := Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i]) hiA hσ0.le
          have h0 := Real.rpow_nonneg (hΔ i) σ
          nlinarith
        _ = C₁ * ∑ i ∈ Finset.range n, ((t (i + 1) - t i) +
              (2 + p + (n : ℝ)) ^ σ * (t (i + 1) - t i) ^ σ) := (Finset.mul_sum _ _ _).symm
    have hcon := KineticRiesz.Impl.LaneD.X7g.globalP_concavity hσ0 hσ1 hC₁ hA0 hΔ hsumL hMA hM
    have h1 : C₁ * L ^ σ * (2 + p + n) ≤ 1 / 2 * (2 + p + n) :=
      mul_le_mul_of_nonneg_right hCL hA0
    linarith
  have hex : ∃ n, phi V (t n) (t (n + 1)) < 1 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * C₁ * L + 2 + p)
    have := hcount n (fun i _ => hcon i)
    linarith
  classical
  have hN : phi V (t (Nat.find hex)) (t (Nat.find hex + 1)) < 1 := Nat.find_spec hex
  have hNmin : ∀ i < Nat.find hex, 1 ≤ phi V (t i) (t (i + 1)) := fun i hi =>
    not_lt.1 (Nat.find_min hex hi)
  have hNle : ((Nat.find hex : ℕ) : ℝ) ≤ 2 * C₁ * L + 2 + p := hcount _ hNmin
  have hend : t (Nat.find hex + 1) = b' := htend _ hN
  have hcover : ∀ m : ℕ, ∀ u ∈ Icc a (t (m + 1)), ∃ n ≤ m, u ∈ Icc (t n) (t (n + 1)) := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨0, le_rfl, by rw [ht0]; exact hu⟩
    | succ m ih =>
      intro u hu
      by_cases h : u ≤ t (m + 1)
      · obtain ⟨n, hn, hu'⟩ := ih u ⟨hu.1, h⟩
        exact ⟨n, hn.trans (Nat.le_succ m), hu'⟩
      · exact ⟨m + 1, le_rfl, ⟨(not_le.1 h).le, hu.2⟩⟩
  intro u hu z
  obtain ⟨n, hn, hun⟩ := hcover (Nat.find hex) u ⟨hu.1, by rw [hend]; exact hu.2⟩
  calc ‖V u z - w z‖ = ‖(V u z - V (t n) z) + (V (t n) z - w z)‖ := by congr 1; abel
    _ ≤ ‖V u z - V (t n) z‖ + ‖V (t n) z - w z‖ := norm_add_le _ _
    _ ≤ 3 + 2 * C₁ * L + 2 * p := by
      have h1 := hstep1 n u hun z
      have h2 := henv n z
      have h3 : (n : ℝ) ≤ (Nat.find hex : ℕ) := by exact_mod_cast hn
      linarith

end KineticRiesz.Impl.LaneI.X7gGP5d
