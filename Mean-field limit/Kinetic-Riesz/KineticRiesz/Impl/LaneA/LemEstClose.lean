module

public import KineticRiesz.Impl.LaneA.CharFlow

/-!
# lem:est LE-9b, part 1 (author A): quantitative multi-species closeness of characteristic flows

Quantitative form of `LemEstUniq.multiFlow_eq_of_force_close`: if the force gap of every species is
controlled by `K₁` times the flow gap of all species plus a source term `a ≥ 0`, then the flow gap is at most
`a t e^{A t}`, `A = 1 + L + K₁` (`L` a Lipschitz constant of the first family of forces). This is the
Gronwall step of l.4031-4038 ("subtracting the characteristic equations now gives
`|Ψ_{i,0,t}(z) - Φ_t(z)| ≲ ∫_0^t (|Ψ_{i,0,u}(z) - Φ_u(z)| + E(u) + ε_n²) du ≲ ε_n²`"), in the Lagrangian
form: the first family is the smooth Vlasov flow (uniform Lipschitz force), the second the comparison flows,
and `a` collects `‖ζ S_i‖_∞ ≲ ε_n²` (eq:self). Unverified route context: Workers/A/notes/LE9B_ROUTE.txt.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstClose

open KineticRiesz

variable {d : ℕ}

theorem hasDerivAt_closeBound (a A D0 : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a * s * Real.exp (A * s) + D0 * (A * s) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (a * Real.exp (A * s) + a * s * (Real.exp (A * s) * A) +
        A * (D0 * (A * s) ^ m / (m.factorial : ℝ))) s := by
  have h1 : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (A * s)) (Real.exp (A * s) * A) s := by
    simpa using ((hasDerivAt_id s).const_mul A).exp
  have h3 := LaneA.hasDerivAt_powFact D0 A m s
  have := (h1.mul h2).add h3
  convert this using 1

/-- **LE-9b (1).** Quantitative multi-species flow closeness with a force source term. -/
theorem multiFlow_close_of_force_close {n : ℕ} {T : ℝ} {F F' : Fin n → ℝ → Pos d → Pos d}
    {Φ Φ' : Fin n → ℝ → Phase d → Phase d} {L : ℝ≥0} {K1 D0 a : ℝ} (hK1 : 0 ≤ K1) (ha : 0 ≤ a)
    (hLip : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F i t))
    (hΦ0 : ∀ i z, Φ i 0 z = z)
    (hΦ : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ i u z) ((Φ i t z).2, F i t (Φ i t z).1) (Icc 0 T) t)
    (hΦ0' : ∀ i z, Φ' i 0 z = z)
    (hΦ' : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ' i u z) ((Φ' i t z).2, F' i t (Φ' i t z).1) (Icc 0 T) t)
    (hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ i t z - Φ' i t z‖ ≤ D0)
    (hclose : ∀ g : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ g t) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ j t z - Φ' j t z‖ ≤ g t) →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F i t x - F' i t x‖ ≤ K1 * g t + a) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Φ i t z - Φ' i t z‖ ≤ a * t * Real.exp ((1 + L + K1) * t) := by
  intro i₀ t₀ ht₀ z₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hL := NNReal.coe_nonneg L
  set A : ℝ := 1 + L + K1 with hAdef
  have hA : 1 ≤ A := by linarith
  have hD0n : 0 ≤ D0 := (norm_nonneg _).trans (hD0 i₀ 0 ⟨le_rfl, hT⟩ 0)
  set G : ℕ → ℝ → ℝ := fun m s => a * s * Real.exp (A * s) + D0 * (A * s) ^ m / (m.factorial : ℝ)
    with hGdef
  have gnn : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ G m s := fun m s hs =>
    add_nonneg (mul_nonneg (mul_nonneg ha hs) (Real.exp_pos _).le)
      (div_nonneg (mul_nonneg hD0n (pow_nonneg (mul_nonneg (by linarith) hs) m))
        (Nat.cast_nonneg _))
  have ind : ∀ m : ℕ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ j t z - Φ' j t z‖ ≤ G m t := by
    intro m
    induction m with
    | zero =>
      intro j t ht z
      have h1 : 0 ≤ a * t * Real.exp (A * t) :=
        mul_nonneg (mul_nonneg ha ht.1) (Real.exp_pos _).le
      have := hD0 j t ht z
      simp only [hGdef, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
    | succ m ih =>
      have hc := hclose (G m) (fun s hs => gnn m s hs.1) ih
      intro j t ht z
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s => Φ j s z - Φ' j s z)
        (f' := fun s => ((Φ j s z).2, F j s (Φ j s z).1) - ((Φ' j s z).2, F' j s (Φ' j s z).1))
        (B := G (m + 1))
        (B' := fun s => a * Real.exp (A * s) + a * s * (Real.exp (A * s) * A) +
          A * (D0 * (A * s) ^ m / (m.factorial : ℝ)))
        (fun s hs => (hΦ j z s hs).continuousWithinAt.sub (hΦ' j z s hs).continuousWithinAt)
        (fun s hs => ((hΦ j z s (Ico_subset_Icc_self hs)).sub
          (hΦ' j z s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem hs))
        (by simp [hΦ0, hΦ0', hGdef])
        (fun s => hasDerivAt_closeBound a A D0 m s) (fun s hs => ?_) ht
      have hs' := Ico_subset_Icc_self hs
      have he := ih j s hs' z
      have hg := gnn m s hs.1
      set g := G m s with hg_def
      set e := ‖Φ j s z - Φ' j s z‖
      have hX : ‖(Φ j s z).1 - (Φ' j s z).1‖ ≤ e := norm_fst_le (Φ j s z - Φ' j s z)
      have hF1 : ‖F j s (Φ j s z).1 - F j s (Φ' j s z).1‖ ≤ L * ‖(Φ j s z).1 - (Φ' j s z).1‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact (hLip j s hs').dist_le_mul _ _
      have hF2 := hc j s hs' (Φ' j s z).1
      have hF : ‖F j s (Φ j s z).1 - F' j s (Φ' j s z).1‖ ≤ L * e + (K1 * g + a) := by
        have := norm_add_le (F j s (Φ j s z).1 - F j s (Φ' j s z).1)
          (F j s (Φ' j s z).1 - F' j s (Φ' j s z).1)
        rw [sub_add_sub_cancel] at this
        have := mul_le_mul_of_nonneg_left hX hL
        linarith
      have hV : ‖(Φ j s z).2 - (Φ' j s z).2‖ ≤ e := norm_snd_le (Φ j s z - Φ' j s z)
      -- the comparison: `A g + a ≤ B' s`
      have hexp : 1 ≤ Real.exp (A * s) := Real.one_le_exp (mul_nonneg (by linarith) hs.1)
      have hB' : A * g + a ≤ a * Real.exp (A * s) + a * s * (Real.exp (A * s) * A) +
          A * (D0 * (A * s) ^ m / (m.factorial : ℝ)) := by
        have hgd : g = a * s * Real.exp (A * s) + D0 * (A * s) ^ m / (m.factorial : ℝ) := rfl
        rw [hgd]
        have : a ≤ a * Real.exp (A * s) := le_mul_of_one_le_right ha hexp
        nlinarith
      have he0 : 0 ≤ e := norm_nonneg _
      rw [Prod.mk_sub_mk]
      refine (norm_prod_le_iff.2 ⟨?_, ?_⟩).trans hB'
      · nlinarith
      · have : L * e ≤ L * g := mul_le_mul_of_nonneg_left he hL
        nlinarith
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (A * t₀)).const_mul D0
  rw [mul_zero] at hlim
  have hlim' := hlim.const_add (a * t₀ * Real.exp (A * t₀))
  rw [add_zero] at hlim'
  exact ge_of_tendsto' hlim' fun m => by
    have := ind m i₀ t₀ ht₀ z₀
    simp only [hGdef] at this
    rw [← mul_div_assoc]
    exact this

/-- **LE-9b (1c), bootstrap ("until E reaches one", l.4013).** For an equi-Lipschitz-in-time family of gaps,
if "every gap `≤ 1` on `[0,t]`" implies "every gap `≤ c` on `[0,t]`" with `c < 1`, and the gaps start `≤ 1`,
then every gap is `≤ c` on the whole interval. -/
theorem bootstrap_equi {ι : Type*} {T c L : ℝ} (hc : c < 1) (hL : 0 ≤ L) {gap : ι → ℝ → ℝ}
    (hLip : ∀ i, ∀ u ∈ Icc (0 : ℝ) T, ∀ u' ∈ Icc (0 : ℝ) T, |gap i u - gap i u'| ≤ L * |u - u'|)
    (h0 : ∀ i, gap i 0 ≤ 1)
    (himp : ∀ t ∈ Icc (0 : ℝ) T, (∀ i, ∀ u ∈ Icc (0 : ℝ) t, gap i u ≤ 1) →
      ∀ i, ∀ u ∈ Icc (0 : ℝ) t, gap i u ≤ c) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, gap i t ≤ c := by
  set δ : ℝ := (1 - c) / (L + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hLδ : L * δ < 1 - c := by
    rw [hδ, mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have key : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, t ≤ k * δ → ∀ i, ∀ u ∈ Icc (0 : ℝ) t, gap i u ≤ c := by
    intro k
    induction k with
    | zero =>
      intro t ht htk
      have ht0 : t = 0 := le_antisymm (by simpa using htk) ht.1
      subst ht0
      refine himp 0 ht fun i u hu => ?_
      have : u = 0 := le_antisymm hu.2 hu.1
      rw [this]; exact h0 i
    | succ k ih =>
      intro t ht htk
      refine himp t ht fun i u hu => ?_
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
      set u₀ := min u (k * δ) with hu₀
      have hk0 : (0 : ℝ) ≤ k * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
      have hu₀0 : 0 ≤ u₀ := le_min hu.1 hk0
      have hu₀T : u₀ ∈ Icc (0 : ℝ) T := ⟨hu₀0, (min_le_left _ _).trans huT.2⟩
      have hg₀ : gap i u₀ ≤ c :=
        ih u₀ hu₀T (min_le_right _ _) i u₀ ⟨hu₀0, le_rfl⟩
      have hdist : |u - u₀| ≤ δ := by
        rcases le_total u (k * δ) with h | h
        · rw [hu₀, min_eq_left h, sub_self, abs_zero]; exact hδ0.le
        · rw [hu₀, min_eq_right h, abs_of_nonneg (by linarith)]
          have : u ≤ (k + 1 : ℕ) * δ := hu.2.trans htk
          push_cast at this
          linarith
      have hl := hLip i u huT u₀ hu₀T
      have : L * |u - u₀| ≤ L * δ := mul_le_mul_of_nonneg_left hdist hL
      have := (le_abs_self _).trans hl
      linarith
  intro i t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have : t ≤ k * δ := by
    have := (div_le_iff₀ hδ0).1 hk
    linarith [ht.2]
  exact key k t ht this i t ⟨ht.1, le_rfl⟩

end KineticRiesz.Impl.LaneA.LemEstClose
