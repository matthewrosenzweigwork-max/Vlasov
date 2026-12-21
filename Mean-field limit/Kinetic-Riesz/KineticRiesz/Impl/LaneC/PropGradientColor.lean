module

public import KineticRiesz.Frozen.LaneC.Sec2.Qgrad
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# prop:gradient node G3 (`#coloring`, l.2506-2511)

"For `Q` only, color the labels independently with three colors and restrict `i, j` and the sources of
the displayed `A_i^{ij}` respectively to the three colors. Leave the shifts unchanged. Averaging restores
`Q/27`."  We prove the exact identity `Qgrad = 27 · 3^{-N} · Σ_col QgradCol col` (uniform average over the
`3^N` colorings), where `QgradCol` keeps the shifts `X̃` (sources `keep`) and restricts `i` to colour 0,
`j` to colour 1 and the sources of `A_i^{ij}` to colour 2.  The only inputs are interval integrability of
the single-source field `w ↦ L♮_w(z_i(w), z_k(w))` and of the `u`-integrand of eq:Qgrad (as a linear form
in the displayed vector); both are discharged in the provider (node G12).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Counting colourings -/

/-- Exactly `3^N / 27` colourings `Fin N → Fin 3` take prescribed values at three distinct labels. -/
theorem card_colorings_three {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : Fin 3) :
    (Finset.univ.filter (fun col : Fin N → Fin 3 => col i = a ∧ col j = b ∧ col k = c)).card * 27
      = 3 ^ N := by
  classical
  set S : Finset (Fin N) := {i, j, k} with hS
  have hSc : S.card = 3 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hN : 3 ≤ N := by
    have := Finset.card_le_univ S
    simpa [hSc] using this
  let t : Fin N → Finset (Fin 3) := fun l =>
    if l = i then {a} else if l = j then {b} else if l = k then {c} else Finset.univ
  have hset : Finset.univ.filter (fun col : Fin N → Fin 3 => col i = a ∧ col j = b ∧ col k = c)
      = Fintype.piFinset t := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨h1, h2, h3⟩ l
      split_ifs with h4 h5 h6 <;> simp_all
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using h i
      · simpa [Ne.symm hij] using h j
      · simpa [Ne.symm hik, Ne.symm hjk] using h k
  have hcard : ∀ l, (t l).card = if l ∈ S then 1 else 3 := by
    intro l
    simp only [t, hS, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  rw [hset, Fintype.card_piFinset]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hc : (Finset.univ.filter (fun l => l ∉ S)).card = N - 3 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [hSc]
  rw [hc, show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel hN]

open Classical in
/-- Averaging over the `3^N` colourings restores a sum over ordered distinct triples, up to `1/27`. -/
theorem sum_colorings_triple {N : ℕ} (keep : Finset (Fin N)) (q : Fin N → Fin N → Fin N → ℝ) :
    (∑ col : Fin N → Fin 3, ∑ i ∈ keep.filter (fun i => col i = 0),
        ∑ j ∈ keep.filter (fun j => col j = 1),
          ∑ k ∈ (keep.filter (fun k => col k = 2)).filter (fun k => k ≠ i ∧ k ≠ j), q i j k) * 27 =
      (3 : ℝ) ^ N * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        ∑ k ∈ keep.filter (fun k => k ≠ i ∧ k ≠ j), q i j k := by
  have key : ∀ col : Fin N → Fin 3,
      (∑ i ∈ keep.filter (fun i => col i = 0), ∑ j ∈ keep.filter (fun j => col j = 1),
          ∑ k ∈ (keep.filter (fun k => col k = 2)).filter (fun k => k ≠ i ∧ k ≠ j), q i j k) =
        ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i), ∑ k ∈ keep.filter (fun k => k ≠ i ∧ k ≠ j),
          if col i = 0 ∧ col j = 1 ∧ col k = 2 then q i j k else 0 := by
    intro col
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : col i = 0
    · simp only [hi, ite_true, true_and]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : col j = 1
      · by_cases hji : j = i
        · subst hji; simp_all
        · simp only [hj, hji, ite_true, true_and, ne_eq, not_false_eq_true]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp_all
      · simp [hj]
    · simp [hi]
  simp_rw [key]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter] at hj hk
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h := card_colorings_three (Ne.symm hj.2) hk.2.1.symm hk.2.2.symm (0 : Fin 3) 1 2
  have h' : ((Finset.univ.filter (fun col : Fin N → Fin 3 => col i = 0 ∧ col j = 1 ∧ col k = 2)).card : ℝ)
      * 27 = 3 ^ N := by exact_mod_cast h
  rw [← h']; ring

/-! ### The colour-restricted `Q` -/

/-- The displayed field `A_i^{ij}` of eq:Qgrad with shift sources `src`: `V_i^{ij}` or `U_i^{ij}/H`. -/
@[expose] def Afield (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t : ℝ) (Achoice : Bool) : Pos d :=
  if Achoice then Vshift K χ r₀ M δ H α f Zf src Z i j t
  else H⁻¹ • Ushift K χ r₀ M δ H α f Zf src Z i j t

/-- The `u`-integrand of eq:Qgrad, as a function of the displayed vector `v` (shifts `X̃` with sources
`keep`). -/
@[expose] def qIntegrand (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (scoreAt orient : Bool)
    (Z : Config d N) (i j : Fin N) (v : Pos d) (u : ℝ) : ℝ :=
  ξ u *
    inner ℝ
      (ψ (aAt a₀ Zf u (flowAt Zf u t (Z (if scoreAt then i else j))) / b) •
        velScore (f u) (flowAt Zf u t (Z (if scoreAt then i else j))))
      ((fderiv ℝ (Kr K χ r)
          (if orient then
            Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
          else
            Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u))
        (P u (Z i) v))

/-- `Q` with `i` restricted to `I₀`, `j` to `I₁` and the sources of the displayed field to `I₂`; the
shifts keep the sources `keep` (l.2506-2508). With `I₀ = I₁ = I₂ = keep` and `j ≠ i` this is `Qgrad`. -/
@[expose] def QgradCol (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (I₀ I₁ I₂ : Finset (Fin N)) (Z : Config d N) : ℝ :=
  h / ((N : ℝ) - 1) * ∑ i ∈ I₀, ∑ j ∈ I₁,
    ∫ u in u₀..t, qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
      (Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice) u

open Classical in
theorem Qgrad_eq_sum_qIntegrand (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (Z : Config d N) :
    Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z =
      h / ((N : ℝ) - 1) * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        ∫ u in u₀..t, qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
          (Afield K χ r₀ M δ H α f Zf keep Z i j t Achoice) u := by
  unfold Qgrad qIntegrand Afield
  rfl

/-! ### Linearity in the sources -/

/-- Single-source contribution to the displayed field: source `k` alone, i.e. the summand of
`Afield` (with its normalisations `H⁻¹` and `(N-1)⁻¹`). -/
@[expose] def aOne (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (Z : Config d N) (i k : Fin N) (t : ℝ) (Achoice : Bool) : Pos d :=
  if Achoice then
    H⁻¹ • ((N : ℝ) - 1)⁻¹ • ∫ w in (max (t - H) 0)..t,
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))
  else
    H⁻¹ • ((N : ℝ) - 1)⁻¹ • ∫ w in (max (t - H) 0)..t, (1 - (t - w) / H) •
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))

open Classical in
theorem Afield_eq_sum (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t : ℝ) (Achoice : Bool)
    (hL : ∀ k ∈ src, IntervalIntegrable (fun w =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) volume
        (max (t - H) 0) t) :
    Afield K χ r₀ M δ H α f Zf src Z i j t Achoice =
      ∑ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j), aOne K χ r₀ M δ H α f Zf Z i k t Achoice := by
  have hL' : ∀ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j), IntervalIntegrable (fun w =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) volume
        (max (t - H) 0) t := fun k hk => hL k (Finset.mem_filter.1 hk).1
  cases Achoice
  · simp only [Afield, Ushift, Bfield, aOne, Bool.false_eq_true, ite_false]
    have hfun : (fun w => (1 - (t - w) / H) • (((N : ℝ) - 1)⁻¹ •
        ∑ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k)))) =
        fun w => ((N : ℝ) - 1)⁻¹ • ∑ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j),
          (1 - (t - w) / H) •
            Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k)) := by
      funext w; rw [smul_comm, Finset.smul_sum]
    rw [hfun, intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum, Finset.smul_sum,
      Finset.smul_sum]
    intro k hk
    exact (hL' k hk).continuousOn_smul (by fun_prop)
  · simp only [Afield, Vshift, Bfield, aOne, ite_true]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum hL', Finset.smul_sum,
      Finset.smul_sum]

theorem integral_qIntegrand_sum (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (scoreAt orient : Bool)
    (Z : Config d N) (i j : Fin N)
    (hq : ∀ v, IntervalIntegrable
      (qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v) volume u₀ t)
    {ι : Type*} (s : Finset ι) (v : ι → Pos d) :
    ∫ u in u₀..t, qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
        (∑ k ∈ s, v k) u =
      ∑ k ∈ s, ∫ u in u₀..t,
        qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j (v k) u := by
  have hfun : (fun u => qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
      (∑ k ∈ s, v k) u) = fun u => ∑ k ∈ s,
        qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j (v k) u := by
    funext u
    simp only [qIntegrand, map_sum, inner_sum, Finset.mul_sum]
  rw [hfun, intervalIntegral.integral_finsetSum fun k _ => hq (v k)]

/-! ### G3: the colouring identity -/

open Classical in
/-- **G3 (`#coloring`, l.2506-2511).** Averaging the colour-restricted `Q` over all `3^N` colourings
restores `Q/27`: `Q = 27 · 3^{-N} Σ_col Q_col`, where `Q_col` restricts `i` to colour 0, `j` to colour 1
and the sources of the displayed field to colour 2, leaving the shifts unchanged. -/
theorem Qgrad_coloring (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (Z : Config d N)
    (hL : ∀ i ∈ keep, ∀ k ∈ keep, IntervalIntegrable (fun w =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) volume
        (max (t - H) 0) t)
    (hq : ∀ i ∈ keep, ∀ j ∈ keep, ∀ v, IntervalIntegrable
      (qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v) volume u₀ t) :
    Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z =
      27 / (3 : ℝ) ^ N * ∑ col : Fin N → Fin 3,
        QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
          (keep.filter (fun i => col i = 0)) (keep.filter (fun j => col j = 1))
          (keep.filter (fun k => col k = 2)) Z := by
  set q : Fin N → Fin N → Fin N → ℝ := fun i j k => ∫ u in u₀..t,
    qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
      (aOne K χ r₀ M δ H α f Zf Z i k t Achoice) u with hqdef
  -- expansion of one pair term over the sources in `S ⊆ keep`
  have hpair : ∀ S : Finset (Fin N), S ⊆ keep → ∀ i ∈ keep, ∀ j ∈ keep,
      ∫ u in u₀..t, qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
          (Afield K χ r₀ M δ H α f Zf S Z i j t Achoice) u =
        ∑ k ∈ S.filter (fun k => k ≠ i ∧ k ≠ j), q i j k := by
    intro S hS i hi j hj
    rw [Afield_eq_sum K χ r₀ M δ H α f Zf S Z i j t Achoice (fun k hk => hL i hi k (hS hk)),
      integral_qIntegrand_sum K χ ψ r₀ M δ H α r b u₀ t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
        (hq i hi j hj)]
  have hQ : Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z =
      h / ((N : ℝ) - 1) * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        ∑ k ∈ keep.filter (fun k => k ≠ i ∧ k ≠ j), q i j k := by
    rw [Qgrad_eq_sum_qIntegrand]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact hpair keep subset_rfl i hi j (Finset.mem_filter.1 hj).1
  have hC : ∀ col : Fin N → Fin 3,
      QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
          (keep.filter (fun i => col i = 0)) (keep.filter (fun j => col j = 1))
          (keep.filter (fun k => col k = 2)) Z =
        h / ((N : ℝ) - 1) * ∑ i ∈ keep.filter (fun i => col i = 0),
          ∑ j ∈ keep.filter (fun j => col j = 1),
            ∑ k ∈ (keep.filter (fun k => col k = 2)).filter (fun k => k ≠ i ∧ k ≠ j), q i j k := by
    intro col
    unfold QgradCol
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact hpair _ (Finset.filter_subset _ _) i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
  simp_rw [hC, ← Finset.mul_sum]
  have hcount := sum_colorings_triple keep q
  rw [hQ]
  have h3 : (3 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize (∑ col : Fin N → Fin 3, ∑ i ∈ keep.filter (fun i => col i = 0),
      ∑ j ∈ keep.filter (fun j => col j = 1),
        ∑ k ∈ (keep.filter (fun k => col k = 2)).filter (fun k => k ≠ i ∧ k ≠ j), q i j k) = X
    at hcount ⊢
  generalize (∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
      ∑ k ∈ keep.filter (fun k => k ≠ i ∧ k ≠ j), q i j k) = Y at hcount ⊢
  have hX : X = 3 ^ N * Y / 27 := by rw [← hcount]; ring
  rw [hX]
  field_simp

open Classical in
/-- G3 in the form consumed by the provider: if every colour-restricted `Q_col` has `L²(μ)` norm at most
`B`, then `‖Q‖_{L²(μ)} ≤ 27 B` (the integrability side conditions of `Qgrad_coloring` holding a.e.). -/
theorem eLpNorm_Qgrad_le_of_coloring (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (μ : Measure (Config d N))
    (hae : ∀ᵐ Z ∂μ,
      (∀ i ∈ keep, ∀ k ∈ keep, IntervalIntegrable (fun w =>
        Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) volume
          (max (t - H) 0) t) ∧
      (∀ i ∈ keep, ∀ j ∈ keep, ∀ v, IntervalIntegrable
        (qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v) volume u₀ t))
    (B : ℝ≥0∞)
    (hB : ∀ col : Fin N → Fin 3, eLpNorm (fun Z =>
      QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
        (keep.filter (fun i => col i = 0)) (keep.filter (fun j => col j = 1))
        (keep.filter (fun k => col k = 2)) Z) 2 μ ≤ B) :
    eLpNorm (fun Z => Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z)
      2 μ ≤ 27 * B := by
  set F : (Fin N → Fin 3) → Config d N → ℝ := fun col Z =>
    QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
      (keep.filter (fun i => col i = 0)) (keep.filter (fun j => col j = 1))
      (keep.filter (fun k => col k = 2)) Z with hF
  have heq : (fun Z => Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z)
      =ᵐ[μ] ((27 / (3 : ℝ) ^ N) • ∑ col, F col) := by
    filter_upwards [hae] with Z hZ
    rw [Qgrad_coloring K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient Z
      hZ.1 hZ.2]
    simp [F, Finset.sum_apply]
  rw [eLpNorm_congr_ae heq, eLpNorm_const_smul]
  have hsum : eLpNorm (∑ col, F col) 2 μ ≤ (3 : ℝ≥0∞) ^ N * B := by
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun col _ => hB col).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; exact le_rfl
  refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
  rw [Real.enorm_of_nonneg (by positivity), ← mul_assoc]
  congr 1
  rw [show (3 : ℝ≥0∞) ^ N = ENNReal.ofReal ((3 : ℝ) ^ N) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  norm_num

end KineticRiesz.Impl.LaneC.PropGradientAux
