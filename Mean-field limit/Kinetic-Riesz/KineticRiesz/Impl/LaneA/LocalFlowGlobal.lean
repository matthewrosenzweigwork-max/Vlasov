module

public import KineticRiesz.Impl.LaneA.LocalFlowSmooth

/-!
# A, L1 (lem:local): global two-sided smooth flows from time `0`

Ingredients:
- `reflF H c r = -H (c - r)`: the reflected field (`IsJC`, same bounds);
- `reverse_solution`: time reversal of a global solution;
- `exists_global_fwd`: one global forward solution family, valid on every `[0, T]`;
- `twoSided Up Um`: forward family of `H` for `t ≥ 0`, forward family of `reflF H 0` at `-t` for `t < 0`;
- `exists_twoSided`: the two-sided flow. It satisfies the integral equation for all `t`, is unique among
  continuous solutions and `C^∞` in `z`, has jointly continuous derivatives, and has derivative bounds on
  `[-T, T]` that depend only on `(B, T, Cs)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory
open scoped ContDiff NNReal

section Reflect

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The reflected field `r ↦ -H (c - r)`. -/
@[expose] def reflF (H : ℝ → B → B) (c : ℝ) : ℝ → B → B := fun r y => -H (c - r) y

theorem isJC_reflF {H : ℝ → B → B} (hH : IsJC H) (c : ℝ) : IsJC (reflF H c) := by
  refine ⟨fun r => (hH.1 (c - r)).neg, fun j => ?_⟩
  have e : (fun p : ℝ × B => iteratedFDeriv ℝ j (reflF H c p.1) p.2) =
      fun p => -iteratedFDeriv ℝ j (H (c - p.1)) p.2 := by
    funext p
    exact iteratedFDeriv_neg_apply (f := H (c - p.1))
  rw [e]
  exact ((hH.2 j).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg

theorem hasDerivBounds_reflF {Cs : ℕ → ℝ} {H : ℝ → B → B} (hb : HasDerivBounds Cs H) (c : ℝ) :
    HasDerivBounds Cs (reflF H c) := by
  intro j hj r y
  have e : iteratedFDeriv ℝ j (reflF H c r) y = -iteratedFDeriv ℝ j (H (c - r)) y :=
    iteratedFDeriv_neg_apply (f := H (c - r))
  rw [e, norm_neg]; exact hb j hj _ y

variable [CompleteSpace B]

/-- Time reversal of a global solution. -/
theorem reverse_solution {F : ℝ → B → B} (hF : Continuous (fun p : ℝ × B => F p.1 p.2))
    {x : ℝ → B} (hx : Continuous x) {x0 : B} (he : ∀ s, x s = x0 + ∫ ρ in (0 : ℝ)..s, F ρ (x ρ))
    (t r : ℝ) : x (t - r) = x t + ∫ σ in (0 : ℝ)..r, reflF F t σ (x (t - σ)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun ρ => F ρ (x ρ)) volume a b := fun a b =>
    (hF.comp (continuous_id.prodMk hx)).intervalIntegrable a b
  have h1 : x (t - r) - x t = ∫ ρ in t..(t - r), F ρ (x ρ) := by
    rw [he (t - r), he t, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hi 0 (t - r)) (hi 0 t)]
  have h2 : ∫ σ in (0 : ℝ)..r, reflF F t σ (x (t - σ)) = ∫ ρ in t..(t - r), F ρ (x ρ) := by
    simp only [reflF]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun ρ => F ρ (x ρ)) t, sub_zero,
      intervalIntegral.integral_symm, neg_neg]
  rw [h2, ← h1, add_sub_cancel]

/-- The reflection identity `∫₀^{-t} -g(-r) dr = ∫₀^t g`. -/
theorem integral_reflect (g : ℝ → B) (t : ℝ) :
    ∫ r in (0 : ℝ)..(-t), -g (-r) = ∫ r in (0 : ℝ)..t, g r := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
    intervalIntegral.integral_symm, neg_neg]

end Reflect

section Global

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem solFam_unique {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H)
    {T : ℝ} {y y' : ℝ → B} {z : B} (hy : ContinuousOn y (Icc 0 T)) (hy' : ContinuousOn y' (Icc 0 T))
    (he : ∀ t ∈ Icc (0 : ℝ) T, y t = z + ∫ s in (0 : ℝ)..t, H s (y s))
    (he' : ∀ t ∈ Icc (0 : ℝ) T, y' t = z + ∫ s in (0 : ℝ)..t, H s (y' s)) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = y' t :=
  Impl.Holtsmark.volterra_unique (G := H) (a := fun _ => z) (hb.nonneg le_rfl) hH.continuous
    (hb.lipschitz (fun s => (hH.1 s).differentiable (by simp))) hy hy' he he'

/-- One global forward solution family, valid on every `[0, T]`. -/
theorem exists_global_fwd {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H) :
    ∃ U : B → ℝ → B, ∀ T, 0 ≤ T → IsSolFam H T U := by
  letI : MeasurableSpace B := borel B
  haveI : BorelSpace B := ⟨rfl⟩
  have hex := fun n : ℕ => (isC1FieldM_of_isJC hH hb).exists_flow (Nat.cast_nonneg (α := ℝ) n)
  choose Y hY using hex
  have hfam : ∀ n : ℕ, IsSolFam H n (fun z t => Y n 0 t z) := fun n z =>
    hY n 0 ⟨le_rfl, Nat.cast_nonneg n⟩ z
  set U : B → ℝ → B := fun z t => Y ⌈t⌉₊ 0 t z with hU
  have key : ∀ (n : ℕ) z, ∀ s ∈ Icc (0 : ℝ) n, U z s = Y n 0 s z := by
    intro n z s hs
    have hm : (⌈s⌉₊ : ℝ) ≤ n := by exact_mod_cast Nat.ceil_le.2 hs.2
    have hsub : Icc (0 : ℝ) ⌈s⌉₊ ⊆ Icc 0 n := Icc_subset_Icc_right hm
    exact solFam_unique hH hb (hfam _ z).1 ((hfam n z).1.mono hsub) (hfam _ z).2
      (fun t ht => (hfam n z).2 t (hsub ht)) s ⟨hs.1, Nat.le_ceil s⟩
  refine ⟨U, fun T hT z => ?_⟩
  set n := ⌈T⌉₊
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 n := Icc_subset_Icc_right (Nat.le_ceil T)
  refine ⟨((hfam n z).1.mono hsub).congr fun s hs => key n z s (hsub hs), fun t ht => ?_⟩
  rw [key n z t (hsub ht)]
  refine ((hfam n z).2 t (hsub ht)).trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  simp only [key n z s (hsub hs')]

/-- The two-sided flow assembled from forward families. -/
@[expose] noncomputable def twoSided (Up Um : B → ℝ → B) (t : ℝ) (z : B) : B :=
  if 0 ≤ t then Up z t else Um z (-t)

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem continuousOn_Ici_of_Icc {X : Type} [TopologicalSpace X] {f : ℝ × B → X}
    (h : ∀ T, 0 ≤ T → ContinuousOn f (Icc 0 T ×ˢ univ)) : ContinuousOn f {p | 0 ≤ p.1} := by
  intro p hp
  have hp0 : 0 ≤ p.1 := hp
  have hc := h (p.1 + 1) (by linarith) p ⟨⟨hp0, by linarith⟩, mem_univ _⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  have hopen : IsOpen {q : ℝ × B | q.1 < p.1 + 1} := isOpen_lt continuous_fst continuous_const
  filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds (show p.1 < p.1 + 1 by linarith))] with q hq
  exact ⟨⟨hq.1, hq.2.le⟩, mem_univ _⟩

end Global

section TwoSided

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem solFam_zero {H : ℝ → B → B} {U : B → ℝ → B} (hU : ∀ T, 0 ≤ T → IsSolFam H T U) (z : B) :
    U z 0 = z := by
  rw [(hU 0 le_rfl z).2 0 ⟨le_rfl, le_rfl⟩, intervalIntegral.integral_same, add_zero]

theorem twoSided_of_nonneg (Up Um : B → ℝ → B) {t : ℝ} (ht : 0 ≤ t) :
    twoSided Up Um t = fun z => Up z t := by
  funext z; simp [twoSided, ht]

theorem twoSided_of_neg (Up Um : B → ℝ → B) {t : ℝ} (ht : t < 0) :
    twoSided Up Um t = fun z => Um z (-t) := by
  funext z; simp [twoSided, not_le.2 ht]

theorem twoSided_of_nonpos {Up Um : B → ℝ → B} (h0 : ∀ z, Up z 0 = Um z 0) {t : ℝ} (ht : t ≤ 0) :
    twoSided Up Um t = fun z => Um z (-t) := by
  rcases ht.lt_or_eq with h | h
  · exact twoSided_of_neg Up Um h
  · subst h; funext z; simp [twoSided, h0]

variable {Cs : ℕ → ℝ} {H : ℝ → B → B} {Up Um : B → ℝ → B}

theorem twoSided_eq (hUp : ∀ T, 0 ≤ T → IsSolFam H T Up)
    (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF H 0) T Um) (t : ℝ) (z : B) :
    twoSided Up Um t z = z + ∫ u in (0 : ℝ)..t, H u (twoSided Up Um u z) := by
  have h0 : ∀ z, Up z 0 = Um z 0 := fun z => by rw [solFam_zero hUp, solFam_zero hUm]
  rcases le_or_gt 0 t with ht | ht
  · rw [twoSided_of_nonneg Up Um ht]; beta_reduce; rw [(hUp t ht z).2 t ⟨ht, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    simp only [twoSided_of_nonneg Up Um hu.1]
  · rw [twoSided_of_neg Up Um ht]; beta_reduce
    rw [(hUm (-t) (by linarith) z).2 (-t) ⟨by linarith, le_rfl⟩]
    congr 1
    calc ∫ r in (0 : ℝ)..(-t), reflF H 0 r (Um z r)
        = ∫ r in (0 : ℝ)..(-t), -(fun u => H u (Um z (-u))) (-r) :=
          intervalIntegral.integral_congr fun r _ => by simp [reflF]
      _ = ∫ u in (0 : ℝ)..t, H u (Um z (-u)) := integral_reflect (fun u => H u (Um z (-u))) t
      _ = ∫ u in (0 : ℝ)..t, H u (twoSided Up Um u z) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_ge ht.le] at hu
          simp only [twoSided_of_nonpos h0 hu.2]

theorem twoSided_unique (hH : IsJC H) (hb : HasDerivBounds Cs H)
    (hUp : ∀ T, 0 ≤ T → IsSolFam H T Up) (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF H 0) T Um)
    (z : B) (y : ℝ → B) (hy : Continuous y)
    (he : ∀ t, y t = z + ∫ u in (0 : ℝ)..t, H u (y u)) (t : ℝ) : y t = twoSided Up Um t z := by
  rcases le_or_gt 0 t with ht | ht
  · rw [twoSided_of_nonneg Up Um ht]
    exact solFam_unique hH hb hy.continuousOn (hUp t ht z).1 (fun s hs => he s)
      (hUp t ht z).2 t ⟨ht, le_rfl⟩
  · rw [twoSided_of_neg Up Um ht]
    have hy0 : y 0 = z := by rw [he 0, intervalIntegral.integral_same, add_zero]
    have hrev : ∀ r, y (0 - r) = z + ∫ σ in (0 : ℝ)..r, reflF H 0 σ (y (0 - σ)) := fun r => by
      rw [reverse_solution hH.continuous hy he 0 r, hy0]
    have := solFam_unique (isJC_reflF hH 0) (hasDerivBounds_reflF hb 0)
      (y := fun r => y (0 - r)) (hy.comp (continuous_const.sub continuous_id)).continuousOn
      (hUm (-t) (by linarith) z).1 (fun r _ => hrev r) (hUm (-t) (by linarith) z).2 (-t)
      ⟨by linarith, le_rfl⟩
    simpa using this

theorem twoSided_contDiff (hH : IsJC H) (hb : HasDerivBounds Cs H)
    (hUp : ∀ T, 0 ≤ T → IsSolFam H T Up) (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF H 0) T Um)
    (t : ℝ) : ContDiff ℝ ∞ (twoSided Up Um t) := by
  refine contDiff_infty.2 fun n => ?_
  rcases le_or_gt 0 t with ht | ht
  · rw [twoSided_of_nonneg Up Um ht]
    obtain ⟨C, hC⟩ := flow_contDiff_nat n (B := B) t Cs ht
    exact (hC H Up hH hb (hUp t ht)).1 t ⟨ht, le_rfl⟩
  · rw [twoSided_of_neg Up Um ht]
    obtain ⟨C, hC⟩ := flow_contDiff_nat n (B := B) (-t) Cs (by linarith)
    exact (hC _ Um (isJC_reflF hH 0) (hasDerivBounds_reflF hb 0) (hUm (-t) (by linarith))).1 (-t)
      ⟨by linarith, le_rfl⟩

theorem twoSided_jointCont (hH : IsJC H) (hb : HasDerivBounds Cs H)
    (hUp : ∀ T, 0 ≤ T → IsSolFam H T Up) (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF H 0) T Um)
    (j : ℕ) : Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (twoSided Up Um p.1) p.2) := by
  have h0 : ∀ z, Up z 0 = Um z 0 := fun z => by rw [solFam_zero hUp, solFam_zero hUm]
  have e : (fun p : ℝ × B => iteratedFDeriv ℝ j (twoSided Up Um p.1) p.2) = fun p =>
      if (fun _ => (0 : ℝ)) p ≤ (fun p : ℝ × B => p.1) p
      then iteratedFDeriv ℝ j (fun z => Up z p.1) p.2
      else (fun q : ℝ × B => iteratedFDeriv ℝ j (fun z => Um z q.1) q.2) (-p.1, p.2) := by
    funext p
    by_cases hp : 0 ≤ p.1
    · simp only [hp, if_true, twoSided_of_nonneg Up Um hp]
    · simp only [hp, if_false, twoSided_of_neg Up Um (not_le.1 hp)]
  rw [e]
  have hP : ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ j (fun z => Up z p.1) p.2)
      {p | 0 ≤ p.1} := continuousOn_Ici_of_Icc fun T hT => by
    obtain ⟨C, hC⟩ := flow_contDiff_nat j (B := B) T Cs hT
    exact (hC H Up hH hb (hUp T hT)).2.1 j le_rfl
  have hM : ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ j (fun z => Um z p.1) p.2)
      {p | 0 ≤ p.1} := continuousOn_Ici_of_Icc fun T hT => by
    obtain ⟨C, hC⟩ := flow_contDiff_nat j (B := B) T Cs hT
    exact (hC _ Um (isJC_reflF hH 0) (hasDerivBounds_reflF hb 0) (hUm T hT)).2.1 j le_rfl
  refine continuous_if_le continuous_const continuous_fst hP ?_ ?_
  · refine hM.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp => ?_
    show 0 ≤ -p.1
    have : p.1 ≤ 0 := hp
    linarith
  · intro p hp
    have hp0 : p.1 = 0 := hp.symm
    have hf : (fun z => Up z p.1) = fun z => Um z (-p.1) := by
      funext z; rw [hp0, neg_zero, h0]
    simp only [hf]

/-- Derivative bounds on `[-T, T]`, uniform in the field (they depend only on `(B, T, Cs)`). -/
theorem twoSided_bounds (T : ℝ) (hT : 0 ≤ T) (Cs : ℕ → ℝ) :
    ∃ C : ℕ → ℝ, ∀ (H : ℝ → B → B) (Up Um : B → ℝ → B), IsJC H → HasDerivBounds Cs H →
      (∀ T, 0 ≤ T → IsSolFam H T Up) → (∀ T, 0 ≤ T → IsSolFam (reflF H 0) T Um) →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc (-T) T, ∀ z, ‖iteratedFDeriv ℝ j (twoSided Up Um t) z‖ ≤ C j := by
  have h := fun k : ℕ => flow_contDiff_nat k (B := B) T Cs hT
  choose C hC using h
  refine ⟨fun j => C j j, fun H Up Um hH hb hUp hUm j hj t ht z => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [twoSided_of_nonneg Up Um h0]
    exact (hC j H Up hH hb (hUp T hT)).2.2 j hj le_rfl t ⟨h0, ht.2⟩ z
  · rw [twoSided_of_neg Up Um h0]
    exact (hC j _ Um (isJC_reflF hH 0) (hasDerivBounds_reflF hb 0) (hUm T hT)).2.2 j hj le_rfl (-t)
      ⟨by linarith, by linarith [ht.1]⟩ z

end TwoSided

end KineticRiesz.LaneA.LocalFlow
