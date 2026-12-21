module

public import KineticRiesz.Impl.LaneC.PropGradientPairs
public import KineticRiesz.Impl.LaneC.PropGradientSquare
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff

/-!
# prop:gradient, node G6 (part a): the removed pair terms do not read the removed labels

Author B. Source l.2552-2566: for disjoint label pairs `p, q`, `F_p⁻` is `F_p` with the labels of `q`
removed from the shift sources. Here: the shift fields `Bfield`, `Eshift`, `Ushift`, `Vshift`, `X̂`, `X̃` and the
pair terms `tPair`, `qPair` depend on the configuration only through the pair endpoints and the sources;
hence the removed pair term is invariant under `resample {q.1, q.2}` (`tPair_resample_sdiff`,
`qPair_resample_sdiff`), the hypothesis of `integral_mul_factor` (G4).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

section Congr

variable (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}

theorem Bfield_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t w : ℝ) :
    Bfield K χ r₀ M δ H α f Zf src Z' i j t w = Bfield K χ r₀ M δ H α f Zf src Z i j t w := by
  unfold Bfield
  rw [hi]
  congr 1
  refine Finset.sum_congr rfl fun k hk' => ?_
  obtain ⟨hks, hki, hkj⟩ := Finset.mem_filter.1 hk'
  rw [hk k hks hki hkj]

theorem Eshift_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src Z' i j t u = Eshift K χ r₀ M δ H α f Zf src Z i j t u := by
  unfold Eshift
  simp only [Bfield_congr K χ r₀ M δ H α f Zf hi hk, hi]

theorem Ushift_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t : ℝ) :
    Ushift K χ r₀ M δ H α f Zf src Z' i j t = Ushift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Ushift
  simp only [Bfield_congr K χ r₀ M δ H α f Zf hi hk]

theorem Vshift_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t : ℝ) :
    Vshift K χ r₀ M δ H α f Zf src Z' i j t = Vshift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Vshift
  simp only [Bfield_congr K χ r₀ M δ H α f Zf hi hk]

theorem Xhat_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t u : ℝ) :
    Xhat K χ r₀ M δ H α f Zf src Z' i j t u = Xhat K χ r₀ M δ H α f Zf src Z i j t u := by
  unfold Xhat
  rw [Eshift_congr K χ r₀ M δ H α f Zf hi hk, hi]

theorem Xtilde_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (ζ t u : ℝ) :
    Xtilde K χ r₀ M δ H α f Zf src Z' i j ζ t u = Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u := by
  unfold Xtilde
  rw [Ushift_congr K χ r₀ M δ H α f Zf hi hk, hi]

theorem Afield_congr {src : Finset (Fin N)} {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) (t : ℝ) (Achoice : Bool) :
    Afield K χ r₀ M δ H α f Zf src Z' i j t Achoice = Afield K χ r₀ M δ H α f Zf src Z i j t Achoice := by
  unfold Afield
  rw [Ushift_congr K χ r₀ M δ H α f Zf hi hk, Vshift_congr K χ r₀ M δ H α f Zf hi hk]

theorem tPair_congr (ψ : ℝ → ℝ) (r b h u₀ t : ℝ) (a₀ : Phase d → ℝ) {src : Finset (Fin N)} (ξ : ℝ → ℝ)
    {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i) (hj : Z' j = Z j)
    (hk : ∀ k ∈ src, k ≠ i → k ≠ j → Z' k = Z k) :
    tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z' i j =
      tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j := by
  have hk' : ∀ k ∈ src, k ≠ j → k ≠ i → Z' k = Z k := fun k hks a c => hk k hks c a
  unfold tPair
  simp only [Xhat_congr K χ r₀ M δ H α f Zf hi hk, Xhat_congr K χ r₀ M δ H α f Zf hj hk', hi]

theorem qPair_congr (ψ : ℝ → ℝ) (r b h u₀ t ζ : ℝ) (a₀ : Phase d → ℝ) {keep : Finset (Fin N)} (ξ : ℝ → ℝ)
    (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool) {I₂ : Finset (Fin N)}
    {Z Z' : Config d N} {i j : Fin N} (hi : Z' i = Z i) (hj : Z' j = Z j)
    (hk : ∀ k ∈ keep, k ≠ i → k ≠ j → Z' k = Z k) (hk₂ : ∀ k ∈ I₂, k ≠ i → k ≠ j → Z' k = Z k) :
    qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z' i j =
      qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j := by
  have hk' : ∀ k ∈ keep, k ≠ j → k ≠ i → Z' k = Z k := fun k hks a c => hk k hks c a
  have hsc : ∀ c : Bool, Z' (if c then i else j) = Z (if c then i else j) := by
    intro c; cases c <;> simp [hi, hj]
  unfold qPair qIntegrand
  simp only [Xtilde_congr K χ r₀ M δ H α f Zf hi hk, Xtilde_congr K χ r₀ M δ H α f Zf hj hk', hi, hsc,
    Afield_congr K χ r₀ M δ H α f Zf hi hk₂]

/-- **G6a for `T_ξ`.** The pair term with the labels of `S` removed from the sources does not read
the coordinates in `S` (when its endpoints are outside `S`). -/
theorem tPair_resample_sdiff (ψ : ℝ → ℝ) (r b h u₀ t : ℝ) (a₀ : Phase d → ℝ) (src S : Finset (Fin N))
    (ξ : ℝ → ℝ) {i j : Fin N} (hi : i ∉ S) (hj : j ∉ S) (Z Y : Config d N) :
    tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ S) ξ (resample S Z Y) i j =
      tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ S) ξ Z i j :=
  tPair_congr K χ r₀ M δ H α f Zf ψ r b h u₀ t a₀ ξ (resample_of_not_mem _ _ hi) (resample_of_not_mem _ _ hj)
    fun _ hk _ _ => resample_of_not_mem _ _ (Finset.mem_sdiff.1 hk).2

/-- **G6a for `Q^{col}`.** The pair term with the labels of `S` removed from the shift sources does not read
the coordinates in `S`, when its endpoints and the displayed-field sources `I₂` avoid `S`. -/
theorem qPair_resample_sdiff (ψ : ℝ → ℝ) (r b h u₀ t ζ : ℝ) (a₀ : Phase d → ℝ) (keep S : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool) {I₂ : Finset (Fin N)}
    (hI₂ : Disjoint I₂ S) {i j : Fin N} (hi : i ∉ S) (hj : j ∉ S) (Z Y : Config d N) :
    qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ S) ξ P Achoice scoreAt orient I₂ (resample S Z Y) i j =
      qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ S) ξ P Achoice scoreAt orient I₂ Z i j :=
  qPair_congr K χ r₀ M δ H α f Zf ψ r b h u₀ t ζ a₀ ξ P Achoice scoreAt orient (resample_of_not_mem _ _ hi)
    (resample_of_not_mem _ _ hj) (fun _ hk _ _ => resample_of_not_mem _ _ (Finset.mem_sdiff.1 hk).2)
    fun _ hk _ _ => resample_of_not_mem _ _ (Finset.disjoint_left.1 hI₂ hk)

/-- **G6b (structure of the removal error, l.2556-2560).** Removing the labels `S` from the sources removes
exactly their summands from the field `B`. -/
theorem Bfield_sdiff_add (src S : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t w : ℝ) :
    Bfield K χ r₀ M δ H α f Zf src Z i j t w =
      Bfield K χ r₀ M δ H α f Zf (src \ S) Z i j t w +
        ((N : ℝ) - 1)⁻¹ • ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k)) := by
  unfold Bfield
  rw [← smul_add]
  congr 1
  have hsub : (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j) ⊆ src.filter (fun k => k ≠ i ∧ k ≠ j) :=
    Finset.filter_subset_filter _ Finset.inter_subset_left
  have hdiff : src.filter (fun k => k ≠ i ∧ k ≠ j) \ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j) =
      (src \ S).filter (fun k => k ≠ i ∧ k ≠ j) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [← Finset.sum_sdiff hsub, hdiff]

/-- With `S` disjoint from the sources, nothing is removed. -/
theorem Bfield_sdiff_of_disjoint {src S : Finset (Fin N)} (h : Disjoint src S) (Z : Config d N) (i j : Fin N)
    (t w : ℝ) :
    Bfield K χ r₀ M δ H α f Zf (src \ S) Z i j t w = Bfield K χ r₀ M δ H α f Zf src Z i j t w := by
  rw [Finset.sdiff_eq_self_of_disjoint h]

/-- At most `|S|` summands are removed. -/
theorem card_removed_le (src S : Finset (Fin N)) (i j : Fin N) :
    ((src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j)).card ≤ S.card :=
  (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.inter_subset_right)

end Congr

section Regular

open Filter Topology KineticRiesz.Exponents KineticRiesz.Impl.LaneC.LemFieldderAux
  KineticRiesz.Impl.LaneC.ShiftsAux

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G6c (l.2587-2593).** For disjoint label pairs `p, q`, the removed pair terms `F_p⁻` (sources
`src \ q`) and `F_q⁻` (sources `src \ p`) factorise: `E[F_p⁻ F_q⁻] = E[E[F_p⁻|ℱ_p] E[F_q⁻|ℱ_q]]`. -/
theorem tPair_removed_factor {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ H α : ℝ) {r : ℝ} (hrpos : 0 < r) (hr1 : r ≤ 1 / 2) {h : ℝ} (hh : 0 < h) {t u₀ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (hN : 1 < (N : ℝ))
    (src : Finset (Fin N)) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1)
    {p q : Fin N × Fin N} (hpq : Disjoint (pairSet p) (pairSet q)) :
    ∫ Z, tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ pairSet q) ξ Z p.1 p.2 *
        tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ pairSet p) ξ Z q.1 q.2 ∂densAtN f t N =
      ∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Z => tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ pairSet q) ξ Z p.1 p.2) Z *
        cmean (fun _ : Fin N => densAt f t) (pairSet q)
          (fun Z => tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf (src \ pairSet p) ξ Z q.1 q.2) Z
        ∂densAtN f t N := by
  obtain ⟨Cs, -, hCs⟩ := tPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  have : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hp1 : p.1 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inl rfl))
  have hp2 : p.2 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inr rfl))
  have hq1 : q.1 ∉ pairSet p := Finset.disjoint_right.1 hpq (mem_pairSet.2 (Or.inl rfl))
  have hq2 : q.2 ∉ pairSet p := Finset.disjoint_right.1 hpq (mem_pairSet.2 (Or.inr rfl))
  unfold densAtN
  exact integral_mul_factor (fun _ : Fin N => densAt f t) hpq
    (measurable_tPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀.1 ha₀.2.1 hψ hb δ H α hrpos h ht hu₀ hu₀t
      _ hξm p.1 p.2)
    (measurable_tPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀.1 ha₀.2.1 hψ hb δ H α hrpos h ht hu₀ hu₀t
      _ hξm q.1 q.2)
    (fun Z => hCs r₀ M δ H α r b h u₀ t N _ ξ Z p.1 p.2 hrpos hr1 hb hh hN hξ ht hu₀ hu₀t)
    (fun Z => hCs r₀ M δ H α r b h u₀ t N _ ξ Z q.1 q.2 hrpos hr1 hb hh hN hξ ht hu₀ hu₀t)
    (fun Z Y => tPair_resample_sdiff K χ r₀ M δ H α f Zf ψ r b h u₀ t a₀ src _ ξ hp1 hp2 Z Y)
    (fun Z Y => tPair_resample_sdiff K χ r₀ M δ H α f Zf ψ r b h u₀ t a₀ src _ ξ hq1 hq2 Z Y)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G6c for `Q^{col}` (l.2587-2593).** For disjoint label pairs `p, q`, with the displayed-field sources
`I₂` (third colour) disjoint from both and `‖A‖ ≤ Ab`, the removed pair terms factorise. -/
theorem qPair_removed_factor {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {r : ℝ} (hrpos : 0 < r) (hr1 : r ≤ 1 / 2) {h : ℝ} (hh : 0 ≤ h)
    (ζ : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (hN : 1 < (N : ℝ))
    (keep I₂ : Finset (Fin N)) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hPm : StronglyMeasurable (Function.uncurry P))
    (hP : ∀ u z, ‖P u z‖ ≤ 1) (Achoice scoreAt orient : Bool) {Ab : ℝ}
    (hAb : ∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H α f Zf I₂ Z m n t Achoice‖ ≤ Ab)
    {p q : Fin N × Fin N} (hpq : Disjoint (pairSet p) (pairSet q)) (hIp : Disjoint I₂ (pairSet p))
    (hIq : Disjoint I₂ (pairSet q)) :
    ∫ Z, qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ pairSet q) ξ P Achoice scoreAt orient I₂ Z p.1 p.2 *
        qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ pairSet p) ξ P Achoice scoreAt orient I₂ Z q.1 q.2
        ∂densAtN f t N =
      ∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
          (fun Z => qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ pairSet q) ξ P Achoice scoreAt orient I₂
            Z p.1 p.2) Z *
        cmean (fun _ : Fin N => densAt f t) (pairSet q)
          (fun Z => qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ pairSet p) ξ P Achoice scoreAt orient I₂
            Z q.1 q.2) Z
        ∂densAtN f t N := by
  obtain ⟨Cs, hCs0, A, hA0, hCs⟩ := qPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  have : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hp1 : p.1 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inl rfl))
  have hp2 : p.2 ∉ pairSet q := Finset.disjoint_left.1 hpq (mem_pairSet.2 (Or.inr rfl))
  have hq1 : q.1 ∉ pairSet p := Finset.disjoint_right.1 hpq (mem_pairSet.2 (Or.inl rfl))
  have hq2 : q.2 ∉ pairSet p := Finset.disjoint_right.1 hpq (mem_pairSet.2 (Or.inr rfl))
  have hhN : 0 ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
  have hτ : 0 ≤ t - u₀ := by linarith
  have hCsb : 0 ≤ Cs * b⁻¹ := mul_nonneg hCs0 (inv_nonneg.2 hb.le)
  have hAr : 0 ≤ A * r ^ (-(1 + s + 1)) := mul_nonneg hA0 (Real.rpow_nonneg hrpos.le _)
  have hbd : ∀ (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N),
      |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Z i j| ≤
        h / ((N : ℝ) - 1) * ((t - u₀) * (Cs * b⁻¹ * (A * r ^ (-(1 + s + 1)) * Ab))) := fun src Z i j =>
    (hCs r₀ M δ H α r b h u₀ t ζ N src I₂ ξ P Achoice scoreAt orient Z i j hrpos hr1 hb hh hN hξ hP ht hu₀
      hu₀t).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hAb Z i j) hAr) hCsb) hτ) hhN)
  unfold densAtN
  exact integral_mul_factor (fun _ : Fin N => densAt f t) hpq
    (measurable_qPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀.1 ha₀.2.1 hψ hb δ hH α r h ζ ht hu₀ hu₀t
      _ I₂ hξm hPm Achoice scoreAt orient p.1 p.2)
    (measurable_qPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀.1 ha₀.2.1 hψ hb δ hH α r h ζ ht hu₀ hu₀t
      _ I₂ hξm hPm Achoice scoreAt orient q.1 q.2)
    (fun Z => hbd _ Z p.1 p.2) (fun Z => hbd _ Z q.1 q.2)
    (fun Z Y => qPair_resample_sdiff K χ r₀ M δ H α f Zf ψ r b h u₀ t ζ a₀ keep _ ξ P Achoice scoreAt orient
      hIq hp1 hp2 Z Y)
    (fun Z Y => qPair_resample_sdiff K χ r₀ M δ H α f Zf ψ r b h u₀ t ζ a₀ keep _ ξ P Achoice scoreAt orient
      hIp hq1 hq2 Z Y)

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
