import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptLaw

/-!
# Total-variation convergence of the prepared laws (supporting estimate `approx_convergence`, first
clause; manuscript the corresponding source passage)

Source (the corresponding source passage). "At fixed `N, ζ` the prepared initial laws converge in total variation as
`j → ∞` because before normalization the `L¹` difference is at most `N ‖f_{0,j} − f_0‖₁`."

Formal content.
* `abs_prod_sub_prod_le_sum`: ordered telescoping `|∏ aᵢ − ∏ bᵢ| ≤ ∑ₖ ∏ᵢ cₖᵢ` (`cₖᵢ = aᵢ` for
  `i < k`, `|aₖ − bₖ|` at `i = k`, `bᵢ` for `i > k`), `a, b ≥ 0`.
* `integral_abs_prod_sub_prod_le`: for probability densities `f, g` on a σ-finite space,
  `∫ |∏ f(zᵢ) − ∏ g(zᵢ)| d z ≤ n ∫ |f − g|` (the source's bound, constant exactly `n`).
* `integral_abs_prod_mul_sub_le`: the same with a weight `0 ≤ A ≤ 1` (the acceptance factor):
  the unnormalized prepared densities differ by at most `n ‖f − g‖₁` in `L¹`.
* `integral_abs_div_sub_div_le`: normalization, `‖U'/p' − U/p‖₁ ≤ 2 ‖U' − U‖₁ / p`.
* `tendsto_prepared_tv`: if `‖f_j − f‖₁ → 0` (probability densities) and `p = ∫ ∏ f · A > 0`, then
  the normalized densities `G_j = p_j⁻¹ ∏ f_j · A` converge to `G = p⁻¹ ∏ f · A` in `L¹`, i.e. the
  laws `G_j dz` converge to `G dz` in total variation (`‖G_j dz − G dz‖_TV = ‖G_j − G‖₁`).
* `tendsto_prepared_tv_accept`: the instance `A = acceptFactor χ η R N` on `(Phase)^N`, for every
  sequence of probability densities `f_{0,j} → f₀` in `L¹` (e.g. mollifications).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep


/-- Ordered telescoping of a difference of products. -/
theorem abs_prod_sub_prod_le_sum {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |∏ i, a i - ∏ i, b i| ≤ ∑ k, ∏ i, (if i < k then a i else if i = k then |a i - b i| else b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have e0 : ∏ i : Fin (n + 1), (if i < 0 then a i else if i = 0 then |a i - b i| else b i) =
        |a 0 - b 0| * ∏ i : Fin n, b i.succ := by
      rw [Fin.prod_univ_succ]
      congr 1
    have es : ∀ k : Fin n, ∏ i : Fin (n + 1), (if i < k.succ then a i else
        if i = k.succ then |a i - b i| else b i) =
        a 0 * ∏ i : Fin n, (if i < k then a i.succ else if i = k then |a i.succ - b i.succ|
          else b i.succ) := by
      intro k
      rw [Fin.prod_univ_succ]
      congr 1
      simp
    rw [e0]
    simp only [es]
    rw [← Finset.mul_sum]
    set A := ∏ i : Fin n, a i.succ
    set B := ∏ i : Fin n, b i.succ
    have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => hb _
    have ha0 := ha 0
    have e : a 0 * A - b 0 * B = (a 0 - b 0) * B + a 0 * (A - B) := by ring
    rw [e]
    calc |(a 0 - b 0) * B + a 0 * (A - B)| ≤ |(a 0 - b 0) * B| + |a 0 * (A - B)| := abs_add_le _ _
      _ = |a 0 - b 0| * B + a 0 * |A - B| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg ha0]
      _ ≤ _ := by gcongr

section Integral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **The source's `L¹` bound**: `∫ |∏ f(zᵢ) − ∏ g(zᵢ)| ≤ n ‖f − g‖₁` for probability densities. -/
theorem integral_abs_prod_sub_prod_le {n : ℕ} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂μ = 1)
    (hg1 : ∫ x, g x ∂μ = 1) :
    ∫ z, |∏ i, f (z i) - ∏ i, g (z i)| ∂(Measure.pi fun _ : Fin n => μ) ≤
      n * ∫ x, |f x - g x| ∂μ := by
  set c : Fin n → Fin n → α → ℝ := fun k i x =>
    if i < k then f x else if i = k then |f x - g x| else g x with hc
  have hci : ∀ k i, Integrable (c k i) μ := by
    intro k i
    simp only [hc]
    split_ifs
    · exact hf
    · exact (hf.sub hg).abs
    · exact hg
  have hcint : ∀ k i, ∫ x, c k i x ∂μ = if i = k then ∫ x, |f x - g x| ∂μ else 1 := by
    intro k i
    simp only [hc]
    split_ifs with h1 h2 h2 <;> first | exact hf1 | rfl | exact hg1 | exact absurd h2 (ne_of_lt h1)
  have hterm : ∀ k, ∫ z, ∏ i, c k i (z i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ x, |f x - g x| ∂μ := by
    intro k
    rw [integral_fintype_prod_eq_prod (f := fun i => c k i)]
    simp only [hcint]
    rw [Finset.prod_eq_single k (fun i _ hik => by simp [hik]) (by simp)]
    simp
  have hpf : Integrable (fun z : Fin n → α => ∏ i, f (z i)) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => f) fun _ => hf
  have hpg : Integrable (fun z : Fin n → α => ∏ i, g (z i)) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => g) fun _ => hg
  have hsum : Integrable (fun z : Fin n → α => ∑ k, ∏ i, c k i (z i)) (Measure.pi fun _ => μ) :=
    integrable_finsetSum _ fun k _ => Integrable.fintype_prod (f := fun i => c k i) (hci k)
  refine (integral_mono (hpf.sub hpg).abs hsum fun z =>
    abs_prod_sub_prod_le_sum (fun i => f (z i)) (fun i => g (z i)) (fun i => hf0 _)
      (fun i => hg0 _)).trans_eq ?_
  rw [integral_finsetSum _ fun k _ => Integrable.fintype_prod (f := fun i => c k i) (hci k)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- With a weight `0 ≤ A ≤ 1`: the unnormalized prepared densities. -/
theorem integral_abs_prod_mul_sub_le {n : ℕ} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂μ = 1)
    (hg1 : ∫ x, g x ∂μ = 1) {A : (Fin n → α) → ℝ} (hAm : Measurable A) (hA0 : ∀ z, 0 ≤ A z)
    (hA1 : ∀ z, A z ≤ 1) :
    ∫ z, |(∏ i, f (z i)) * A z - (∏ i, g (z i)) * A z| ∂(Measure.pi fun _ : Fin n => μ) ≤
      n * ∫ x, |f x - g x| ∂μ := by
  have hpf : Integrable (fun z : Fin n → α => ∏ i, f (z i)) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => f) fun _ => hf
  have hpg : Integrable (fun z : Fin n → α => ∏ i, g (z i)) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => g) fun _ => hg
  have hAb : ∀ z, ‖A z‖ ≤ 1 := fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hA0 z)]; exact hA1 z
  have hi : Integrable (fun z => (∏ i, f (z i)) * A z - (∏ i, g (z i)) * A z)
      (Measure.pi fun _ : Fin n => μ) :=
    (hpf.mul_bdd hAm.aestronglyMeasurable (Eventually.of_forall hAb)).sub
      (hpg.mul_bdd hAm.aestronglyMeasurable (Eventually.of_forall hAb))
  refine (integral_mono hi.abs (hpf.sub hpg).abs fun z => ?_).trans
    (integral_abs_prod_sub_prod_le hf hg hf0 hg0 hf1 hg1)
  simp only
  rw [← sub_mul, abs_mul, abs_of_nonneg (hA0 z)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hA1 z)

end Integral

section Normalize

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Normalization: `‖U'/p' − U/p‖₁ ≤ 2 ‖U' − U‖₁ / p`, `p = ∫ U > 0`, `p' = ∫ U' > 0`. -/
theorem integral_abs_div_sub_div_le {U U' : β → ℝ} (hU : Integrable U ν) (hU' : Integrable U' ν)
    (hU'0 : ∀ z, 0 ≤ U' z) {p p' : ℝ} (hp : ∫ z, U z ∂ν = p) (hp' : ∫ z, U' z ∂ν = p')
    (hppos : 0 < p) (hp'pos : 0 < p') :
    ∫ z, |U' z / p' - U z / p| ∂ν ≤ 2 * (∫ z, |U' z - U z| ∂ν) / p := by
  have hD : Integrable (fun z => |U' z - U z|) ν := (hU'.sub hU).abs
  have hR : Integrable (fun z => |U' z - U z| / p + U' z * |1 / p' - 1 / p|) ν :=
    (hD.div_const p).add (hU'.mul_const _)
  have hL : Integrable (fun z => |U' z / p' - U z / p|) ν :=
    ((hU'.div_const p').sub (hU.div_const p)).abs
  have hpt : ∀ z, |U' z / p' - U z / p| ≤ |U' z - U z| / p + U' z * |1 / p' - 1 / p| := by
    intro z
    have e : U' z / p' - U z / p = (U' z - U z) / p + U' z * (1 / p' - 1 / p) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hppos, abs_mul, abs_of_nonneg (hU'0 z)]
  have h1 := integral_mono hL hR hpt
  rw [integral_add (hD.div_const p) (hU'.mul_const _), integral_div, integral_mul_const, hp'] at h1
  have hdiff : |p' - p| ≤ ∫ z, |U' z - U z| ∂ν := by
    rw [← hp, ← hp', ← integral_sub hU' hU]
    exact abs_integral_le_integral_abs
  have e2 : p' * |1 / p' - 1 / p| = |p' - p| / p := by
    rw [show 1 / p' - 1 / p = (p - p') / (p' * p) by field_simp, abs_div,
      abs_of_pos (mul_pos hp'pos hppos), abs_sub_comm]
    field_simp
  rw [e2] at h1
  have h3 : |p' - p| / p ≤ (∫ z, |U' z - U z| ∂ν) / p := div_le_div_of_nonneg_right hdiff hppos.le
  linarith [show 2 * (∫ z, |U' z - U z| ∂ν) / p = (∫ z, |U' z - U z| ∂ν) / p +
    (∫ z, |U' z - U z| ∂ν) / p by ring]

end Normalize

section Prepared

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **TV convergence of the prepared laws** (the corresponding source passage). -/
theorem tendsto_prepared_tv {n : ℕ} {f : α → ℝ} {fj : ℕ → α → ℝ} (hf : Integrable f μ)
    (hfj : ∀ j, Integrable (fj j) μ) (hf0 : ∀ x, 0 ≤ f x) (hfj0 : ∀ j x, 0 ≤ fj j x)
    (hf1 : ∫ x, f x ∂μ = 1) (hfj1 : ∀ j, ∫ x, fj j x ∂μ = 1)
    (hconv : Tendsto (fun j => ∫ x, |fj j x - f x| ∂μ) atTop (𝓝 0))
    {A : (Fin n → α) → ℝ} (hAm : Measurable A) (hA0 : ∀ z, 0 ≤ A z) (hA1 : ∀ z, A z ≤ 1)
    (hp : 0 < ∫ z, (∏ i, f (z i)) * A z ∂(Measure.pi fun _ : Fin n => μ)) :
    Tendsto (fun j => ∫ z, |(∏ i, fj j (z i)) * A z /
        (∫ z', (∏ i, fj j (z' i)) * A z' ∂(Measure.pi fun _ : Fin n => μ)) -
      (∏ i, f (z i)) * A z / (∫ z', (∏ i, f (z' i)) * A z' ∂(Measure.pi fun _ : Fin n => μ))|
        ∂(Measure.pi fun _ : Fin n => μ)) atTop (𝓝 0) := by
  set M := Measure.pi fun _ : Fin n => μ
  set p := ∫ z', (∏ i, f (z' i)) * A z' ∂M
  set pj := fun j => ∫ z', (∏ i, fj j (z' i)) * A z' ∂M
  have hAb : ∀ z, ‖A z‖ ≤ 1 := fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hA0 z)]; exact hA1 z
  have hU : Integrable (fun z : Fin n → α => (∏ i, f (z i)) * A z) M :=
    (Integrable.fintype_prod (f := fun _ => f) fun _ => hf).mul_bdd hAm.aestronglyMeasurable
      (Eventually.of_forall hAb)
  have hUj : ∀ j, Integrable (fun z : Fin n → α => (∏ i, fj j (z i)) * A z) M := fun j =>
    (Integrable.fintype_prod (f := fun _ => fj j) fun _ => hfj j).mul_bdd
      hAm.aestronglyMeasurable (Eventually.of_forall hAb)
  have hbd : ∀ j, ∫ z, |(∏ i, fj j (z i)) * A z - (∏ i, f (z i)) * A z| ∂M ≤
      n * ∫ x, |fj j x - f x| ∂μ := fun j =>
    integral_abs_prod_mul_sub_le (hfj j) hf (hfj0 j) hf0 (hfj1 j) hf1 hAm hA0 hA1
  have hbd0 : Tendsto (fun j => (n : ℝ) * ∫ x, |fj j x - f x| ∂μ) atTop (𝓝 0) := by
    simpa using hconv.const_mul (n : ℝ)
  -- `p_j → p`, so eventually `p_j > 0`
  have hpj : ∀ j, |pj j - p| ≤ n * ∫ x, |fj j x - f x| ∂μ := by
    intro j
    refine le_trans ?_ (hbd j)
    rw [show pj j - p = ∫ z, ((∏ i, fj j (z i)) * A z - (∏ i, f (z i)) * A z) ∂M from
      (integral_sub (hUj j) hU).symm]
    exact abs_integral_le_integral_abs
  have hev : ∀ᶠ j in atTop, 0 < pj j := by
    filter_upwards [hbd0.eventually (gt_mem_nhds hp)] with j hj
    have := hpj j
    have := neg_abs_le (pj j - p)
    linarith
  have hlim : Tendsto (fun j => 2 * ((n : ℝ) * ∫ x, |fj j x - f x| ∂μ) / p) atTop (𝓝 0) := by
    simpa using (hbd0.const_mul 2).div_const p
  refine squeeze_zero' (Eventually.of_forall fun j => integral_nonneg fun z => abs_nonneg _) ?_ hlim
  filter_upwards [hev] with j hj
  have h := integral_abs_div_sub_div_le hU (hUj j)
    (fun z => mul_nonneg (Finset.prod_nonneg fun i _ => hfj0 j _) (hA0 z)) rfl rfl hp hj
  refine h.trans ?_
  gcongr
  exact hbd j

end Prepared

section Accept

variable {N : ℕ} {f₀ : Phase → ℝ} {χ η : ℝ → ℝ} {L R : ℝ}

/-- **Instance: the acceptance-weighted prepared densities** on `(Phase)^N` (the corresponding source passage). -/
theorem tendsto_prepared_tv_accept (hη : IsExcessCut η L) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hf₀ : IsAdmissibleDatum f₀) {fj : ℕ → Phase → ℝ}
    (hfj : ∀ j, Integrable (fj j)) (hfj0 : ∀ j x, 0 ≤ fj j x) (hfj1 : ∀ j, ∫ x, fj j x = 1)
    (hconv : Tendsto (fun j => ∫ x, |fj j x - f₀ x|) atTop (𝓝 0))
    (hp : 0 < ∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) :
    Tendsto (fun j => ∫ z : Fin N → Phase,
      |(∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
        (∫ z' : Fin N → Phase, (∏ i, fj j (z' i)) * acceptFactor χ η R N (fun i => (z' i).pos)) -
      (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
        (∫ z' : Fin N → Phase, (∏ i, f₀ (z' i)) * acceptFactor χ η R N (fun i => (z' i).pos))|)
      atTop (𝓝 0) := by
  have hfi : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have hf1 : ∫ x, f₀ x = 1 := hf₀.2.2.2
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ hR hN).continuous
  have hAm : Measurable fun z : Fin N → Phase => acceptFactor χ η R N (fun i => (z i).pos) :=
    hacc_c.measurable.comp (measurable_pi_iff.2 fun i =>
      Comparison.measurable_pos.comp (measurable_pi_apply i))
  exact tendsto_prepared_tv (μ := volume) hfi hfj hf₀.1 hfj0 hf1 hfj1 hconv hAm
    (fun z => (acceptFactor_mem hχ _).1) (fun z => (acceptFactor_mem hχ _).2) hp

end Accept

end TerminalFieldCoulomb.Hierarchy
