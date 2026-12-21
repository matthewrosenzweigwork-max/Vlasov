module

public import KineticRiesz.Impl.LaneA.LemEstFlowMP

/-!
# lem:est LE-9a (I), part 1 (author A): uniqueness in the class `IsCompFlow`

"Uniqueness follows by the difference estimate" (l.4008-4012). For two comparison flows `Ψ, Ψ'` in
`IsCompFlow` with the same data, the forward maps `Ψ_{i,0,t}` agree, and hence all two-time maps agree.

Route. Proof-route deviation recorded in notes/LE9A_ROUTE.txt (helper level, no statement change): the
difference estimate is taken in sup norm of the forward flows only. If `‖Ψ_{j,0,t} - Ψ'_{j,0,t}‖ ≤ g t` for
all `j`, then writing `y = Ψ'_{j,0,t} w` gives `μ'_{j,t} y = f₀ w = μ_{j,t} (Ψ_{j,0,t} w)`, so
`|μ_{j,t} - μ'_{j,t}| ≤ Lip(μ_{j,t}) g t` pointwise (the `C¹` bound is part of `IsCompFlow.regular`), and
the field difference is at most `K₁ g t` by F's `norm_integral_phase_kernel_le` (supports in a fixed ball).
A Picard-type factorial iteration (multi-species form of A's staged `charFlow_eq_of_force_close`) closes.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneA.LemEstUniq

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Multi-species form of `LaneA.charFlow_eq_of_force_close`: if the force gap of every species is
controlled by the flow gap of all species, the flows coincide. -/
theorem multiFlow_eq_of_force_close {n : ℕ} {T : ℝ} {F F' : Fin n → ℝ → Pos d → Pos d}
    {Φ Φ' : Fin n → ℝ → Phase d → Phase d} {L : ℝ≥0} {K1 D0 : ℝ} (hK1 : 0 ≤ K1)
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
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F i t x - F' i t x‖ ≤ K1 * g t) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Φ i t = Φ' i t := by
  intro i₀ t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hL := NNReal.coe_nonneg L
  set A : ℝ := 1 + L + K1 with hAdef
  have hA : 1 ≤ A := by linarith
  have hD0n : 0 ≤ D0 := (norm_nonneg _).trans (hD0 i₀ 0 ⟨le_rfl, hT⟩ 0)
  have gnn : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ D0 * (A * s) ^ m / (m.factorial : ℝ) :=
    fun m s hs => div_nonneg (mul_nonneg hD0n (pow_nonneg (mul_nonneg (by linarith) hs) m))
      (Nat.cast_nonneg _)
  have ind : ∀ m : ℕ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖Φ j t z - Φ' j t z‖ ≤ D0 * (A * t) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => intro j t ht z; simpa using hD0 j t ht z
    | succ m ih =>
      have hc := hclose (fun s => D0 * (A * s) ^ m / (m.factorial : ℝ)) (fun s hs => gnn m s hs.1) ih
      intro j t ht z
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s => Φ j s z - Φ' j s z)
        (f' := fun s => ((Φ j s z).2, F j s (Φ j s z).1) - ((Φ' j s z).2, F' j s (Φ' j s z).1))
        (B' := fun s => A * (D0 * (A * s) ^ m / (m.factorial : ℝ)))
        (fun s hs => (hΦ j z s hs).continuousWithinAt.sub (hΦ' j z s hs).continuousWithinAt)
        (fun s hs => ((hΦ j z s (Ico_subset_Icc_self hs)).sub
          (hΦ' j z s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem hs))
        (by simp [hΦ0, hΦ0'])
        (fun s => LaneA.hasDerivAt_powFact D0 A m s) (fun s hs => ?_) ht
      have hs' := Ico_subset_Icc_self hs
      have he := ih j s hs' z
      have hg := gnn m s hs.1
      set g := D0 * (A * s) ^ m / (m.factorial : ℝ)
      set e := ‖Φ j s z - Φ' j s z‖
      have hX : ‖(Φ j s z).1 - (Φ' j s z).1‖ ≤ e := norm_fst_le (Φ j s z - Φ' j s z)
      have hF1 : ‖F j s (Φ j s z).1 - F j s (Φ' j s z).1‖ ≤ L * ‖(Φ j s z).1 - (Φ' j s z).1‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact (hLip j s hs').dist_le_mul _ _
      have hF2 := hc j s hs' (Φ' j s z).1
      have hF : ‖F j s (Φ j s z).1 - F' j s (Φ' j s z).1‖ ≤ L * e + K1 * g := by
        have := norm_add_le (F j s (Φ j s z).1 - F j s (Φ' j s z).1)
          (F j s (Φ' j s z).1 - F' j s (Φ' j s z).1)
        rw [sub_add_sub_cancel] at this
        have := mul_le_mul_of_nonneg_left hX hL
        linarith
      have hV : ‖(Φ j s z).2 - (Φ' j s z).2‖ ≤ e := norm_snd_le (Φ j s z - Φ' j s z)
      rw [Prod.mk_sub_mk]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · nlinarith
      · have : L * e ≤ L * g := mul_le_mul_of_nonneg_left he hL
        nlinarith
  funext z
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (A * t₀)).const_mul D0
  rw [mul_zero] at hlim
  have hle : ‖Φ i₀ t₀ z - Φ' i₀ t₀ z‖ ≤ 0 := ge_of_tendsto' hlim fun m => by
    rw [← mul_div_assoc]; exact ind m i₀ t₀ ht₀ z
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- The difference estimate (l.4008-4012): the field gap is controlled by the forward flow gap. -/
theorem compField_sub_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ Ψ' : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hΨ' : IsCompFlow s q hq f₀ ζ N side Tst Ψ') :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ g : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) Tst, 0 ≤ g t) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Ψ j 0 t z - Ψ' j 0 t z‖ ≤ g t) →
      ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
        ‖compField s f₀ (gridWeight N side) Ψ t x - compField s f₀ (gridWeight N side) Ψ' t x‖ ≤
          K1 * g t := by
  obtain ⟨A, R, hA⟩ := LemEstForce.compDens_bound_lipschitz hΨ
  obtain ⟨A', R', hA'⟩ := LemEstForce.compDens_bound_lipschitz hΨ'
  set W : ℝ := ∑ j, |gridWeight N side j| with hW
  set c : ℝ := fieldConst d s (max R R') with hc
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hc0 : 0 ≤ c := fieldConst_nonneg hsd _
  have hAn : (0 : ℝ) ≤ A.toNNReal := NNReal.coe_nonneg _
  refine ⟨W * ((A.toNNReal : ℝ) * c), mul_nonneg hW0 (mul_nonneg hAn hc0), ?_⟩
  intro g hg0 hg t ht x
  have hT : 0 ≤ Tst := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hgt := hg0 t ht
  -- pointwise density gap
  have hpt : ∀ j y, |compDens f₀ Ψ j t y - compDens f₀ Ψ' j t y| ≤ A.toNNReal * g t := by
    intro j y
    set w := Ψ' j t 0 y with hw
    have hy : Ψ' j 0 t w = y := by
      have := congrFun (hΨ'.flow_comp j t ht 0 h0 t ht) y
      rw [hΨ'.flow_id j t ht] at this
      exact this
    have e1 : compDens f₀ Ψ' j t y = compDens f₀ Ψ j t (Ψ j 0 t w) := by
      simp only [compDens]
      have := congrFun (hΨ.flow_comp j 0 h0 t ht 0 h0) w
      rw [hΨ.flow_id j 0 h0] at this
      simp only [Function.comp_apply, id] at this
      rw [this]
    rw [e1, ← hy]
    have hl := ((hA t ht).2.1 j).dist_le_mul (Ψ' j 0 t w) (Ψ j 0 t w)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hg j t ht w) hAn)
  have hmeas : ∀ (Φ : Fin n → ℝ → ℝ → Phase d → Phase d), IsCompFlow s q hq f₀ ζ N side Tst Φ →
      ∀ j, Measurable (compDens f₀ Φ j t) := fun Φ hΦ j =>
    (((hΦ.regular.choose_spec.choose_spec j t ht).1).continuous).measurable
  have hterm : ∀ j, ‖∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Ψ j t)) -
      ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Ψ' j t))‖ ≤
        (A.toNNReal * g t) * c := by
    intro j
    rw [integral_densMeas_kernel (hmeas Ψ hΨ j), integral_densMeas_kernel (hmeas Ψ' hΨ' j)]
    have hR1 : ∀ y, max (compDens f₀ Ψ j t y) 0 ≠ 0 → ‖y‖ ≤ max R R' := fun y hy =>
      ((hA t ht).2.2 j y (fun h => hy (by rw [h, max_self]))).trans (le_max_left _ _)
    have hR2 : ∀ y, max (compDens f₀ Ψ' j t y) 0 ≠ 0 → ‖y‖ ≤ max R R' := fun y hy =>
      ((hA' t ht).2.2 j y (fun h => hy (by rw [h, max_self]))).trans (le_max_right _ _)
    have hB1 : ∀ y, |max (compDens f₀ Ψ j t y) 0| ≤ |A| := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (((hA t ht).1 j y).trans (le_abs_self _))) (abs_nonneg _)
    have hB2 : ∀ y, |max (compDens f₀ Ψ' j t y) 0| ≤ |A'| := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (((hA' t ht).1 j y).trans (le_abs_self _))) (abs_nonneg _)
    have i1 := integrable_phase_kernel hd hs0 hsd ((hmeas Ψ hΨ j).max measurable_const) hB1 hR1 x
    have i2 := integrable_phase_kernel hd hs0 hsd ((hmeas Ψ' hΨ' j).max measurable_const) hB2 hR2 x
    rw [← integral_sub i1 i2]
    have e : (fun y : Phase d => max (compDens f₀ Ψ j t y) 0 • rieszForce s (x - y.1) -
        max (compDens f₀ Ψ' j t y) 0 • rieszForce s (x - y.1)) =
        fun y => (max (compDens f₀ Ψ j t y) 0 - max (compDens f₀ Ψ' j t y) 0) •
          rieszForce s (x - y.1) := funext fun y => (sub_smul _ _ _).symm
    rw [e]
    refine norm_integral_phase_kernel_le hd hs0 hsd (fun y => ?_) (fun y hy => ?_) x
    · exact (abs_max_sub_max_le_abs _ _ _).trans (hpt j y)
    · by_cases h1 : max (compDens f₀ Ψ j t y) 0 = 0
      · exact hR2 y (fun h2 => hy (by rw [h1, h2, sub_self]))
      · exact hR1 y h1
  unfold compField
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [hW, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |gridWeight N side j| * ‖_‖ ≤ |gridWeight N side j| * ((A.toNNReal * g t) * c) :=
        mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)
    _ = |gridWeight N side j| * (A.toNNReal * c) * g t := by ring

/-- **Uniqueness in `IsCompFlow`** (l.4008-4012), forward maps. -/
theorem compFlow_fwd_unique (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ Ψ' : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hΨ' : IsCompFlow s q hq f₀ ζ N side Tst Ψ') :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, Ψ i 0 t = Ψ' i 0 t := by
  intro i₀ t₀ ht₀
  have hT : 0 ≤ Tst := ht₀.1.trans ht₀.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  obtain ⟨L, B, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  obtain ⟨L', B', hLB'⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ'
  obtain ⟨K1, hK1, hcl⟩ := compField_sub_le hd hs0 hsd hΨ hΨ'
  set F : Fin n → ℝ → Pos d → Pos d := fun i u x =>
    ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x with hF
  set F' : Fin n → ℝ → Pos d → Pos d := fun i u x =>
    ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ' u x with hF'
  set Bn : ℝ≥0 := B.toNNReal
  set Bn' : ℝ≥0 := B'.toNNReal
  have hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖F i t x‖ ≤ Bn := fun i t ht x =>
    ((hLB i t ht).2 x).trans (Real.le_coe_toNNReal B)
  have hB' : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖F' i t x‖ ≤ Bn' := fun i t ht x =>
    ((hLB' i t ht).2 x).trans (Real.le_coe_toNNReal B')
  have hode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u => Ψ i 0 u z)
      ((Ψ i 0 t z).2, F i t (Ψ i 0 t z).1) (Icc 0 Tst) t := fun i z t ht =>
    hΨ.flow_ode i z 0 h0 t ht
  have hode' : ∀ i z, ∀ t ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u => Ψ' i 0 u z)
      ((Ψ' i 0 t z).2, F' i t (Ψ' i 0 t z).1) (Icc 0 Tst) t := fun i z t ht =>
    hΨ'.flow_ode i z 0 h0 t ht
  have hid : ∀ i z, Ψ i 0 0 z = z := fun i z => by rw [hΨ.flow_id i 0 h0]; rfl
  have hid' : ∀ i z, Ψ' i 0 0 z = z := fun i z => by rw [hΨ'.flow_id i 0 h0]; rfl
  set D0 : ℝ := (Bn + Bn') * Tst + (Bn + Bn') * Tst * Tst with hD0def
  have hBn := NNReal.coe_nonneg Bn
  have hBn' := NNReal.coe_nonneg Bn'
  have hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Ψ i 0 t z - Ψ' i 0 t z‖ ≤ D0 := by
    intro i t ht z
    have v := LaneA.charFlow_vel_sub (hB i) (hode i) z le_rfl ht.1 ht.2
    have x := LaneA.charFlow_pos_taylor (hB i) (hode i) z le_rfl ht.1 ht.2
    have v' := LaneA.charFlow_vel_sub (hB' i) (hode' i) z le_rfl ht.1 ht.2
    have x' := LaneA.charFlow_pos_taylor (hB' i) (hode' i) z le_rfl ht.1 ht.2
    rw [hid, sub_zero] at v x
    rw [hid', sub_zero] at v' x'
    have hBT : ((Bn : ℝ) + Bn') * t ≤ (Bn + Bn') * Tst :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hBTT : ((Bn : ℝ) + Bn') * t * t ≤ (Bn + Bn') * Tst * Tst :=
      mul_le_mul hBT ht.2 ht.1 (by positivity)
    have hTT : 0 ≤ ((Bn : ℝ) + Bn') * Tst * Tst := by positivity
    have hT1 : 0 ≤ ((Bn : ℝ) + Bn') * Tst := by positivity
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have e : (Ψ i 0 t z - Ψ' i 0 t z).1 =
          ((Ψ i 0 t z).1 - z.1 - t • z.2) - ((Ψ' i 0 t z).1 - z.1 - t • z.2) := by
        simp only [Prod.fst_sub]; abel
      rw [e]
      have := norm_sub_le ((Ψ i 0 t z).1 - z.1 - t • z.2) ((Ψ' i 0 t z).1 - z.1 - t • z.2)
      nlinarith
    · have e : (Ψ i 0 t z - Ψ' i 0 t z).2 = ((Ψ i 0 t z).2 - z.2) - ((Ψ' i 0 t z).2 - z.2) := by
        simp only [Prod.snd_sub]; abel
      rw [e]
      have := norm_sub_le ((Ψ i 0 t z).2 - z.2) ((Ψ' i 0 t z).2 - z.2)
      nlinarith
  refine multiFlow_eq_of_force_close (Φ := fun i => Ψ i 0) (Φ' := fun i => Ψ' i 0) (F := F)
    (F' := F') (L := L) hK1 (fun i t ht => (hLB i t ht).1) hid hode hid' hode' hD0
    (fun g hg0 hg i t ht x => ?_) i₀ t₀ ht₀
  simp only [hF, hF', add_sub_add_left_eq_sub]
  exact hcl g hg0 hg t ht x

/-- **Uniqueness in `IsCompFlow`** (l.4008-4012): all two-time maps agree. -/
theorem compFlow_unique (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ Ψ' : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hΨ' : IsCompFlow s q hq f₀ ζ N side Tst Ψ') :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, Ψ i t u = Ψ' i t u := by
  intro i t ht u hu
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, ht.1.trans ht.2⟩
  have hf := compFlow_fwd_unique hd hs0 hsd hζ hΨ hΨ'
  have hback : Ψ i t 0 = Ψ' i t 0 := by
    have a1 := hΨ.flow_comp i 0 h0 t ht 0 h0
    have a2 := hΨ'.flow_comp i t ht 0 h0 t ht
    rw [hΨ.flow_id i 0 h0] at a1
    rw [hΨ'.flow_id i t ht, ← hf i t ht] at a2
    calc Ψ i t 0 = Ψ i t 0 ∘ (Ψ i 0 t ∘ Ψ' i t 0) := by rw [a2]; rfl
      _ = (Ψ i t 0 ∘ Ψ i 0 t) ∘ Ψ' i t 0 := rfl
      _ = Ψ' i t 0 := by rw [a1]; rfl
  rw [← hΨ.flow_comp i t ht 0 h0 u hu, ← hΨ'.flow_comp i t ht 0 h0 u hu, hback, hf i u hu]

end KineticRiesz.Impl.LaneA.LemEstUniq
