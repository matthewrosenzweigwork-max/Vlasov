module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Order.Filter.ENNReal
public import KineticRiesz.Impl.LemMom
public import KineticRiesz.Frozen.LemMom.IsCentered
public import KineticRiesz.Frozen.LemMom.UstatNonident
public import KineticRiesz.Frozen.LemMom.KernelB
public import KineticRiesz.Frozen.LemMom.KernelL
public import KineticRiesz.Frozen.LemMom.KernelM
public import KineticRiesz.Frozen.Shared.ustat

/-!
# lem:stats, clause (b) (eq:moment), node S-b (lane B)

Source l.775-777, proof l.797-801: apply eq:nonident (`KineticRiesz.Impl.LemMom.nonident`, sealed with
`lem_mom`) with `n = N`, the coordinate projections under `μ^{⊗N}` and the kernels
`N/(N-1) (b(z,z') + b(z',z))`. Their `B, L, M` are at most `4‖b‖₂, 4 d₂(b), 4‖b‖_∞` for `N ≥ 2`.
`C_j = 48 j · 4 (1 + √(2j) + j)`. All declarations are unconditional.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.LemStats

/-- Sum over ordered distinct pairs = sum over increasing pairs of the symmetrized summand. -/
lemma sum_ne_eq_sum_lt {n : ℕ} (f : Fin n × Fin n → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2), f p =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (f p + f p.swap) := by
  have hsplit : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) (fun p _ => ?_)
  · simp
  · simp

variable {E : Type*} [MeasurableSpace E]

/-- The symmetrized kernel `c (b(z,z') + b(z',z))`. -/
@[expose] noncomputable def symK (c : ℝ) (b : E → E → ℝ) : E → E → ℝ :=
  fun x y => c * (b x y + b y x)

lemma symK_centered {μ : Measure E} [IsProbabilityMeasure μ] {b : E → E → ℝ}
    (hb : IsCentered μ μ b) (c : ℝ) : IsCentered μ μ (symK c b) := by
  have hint := hb.1
  have hsw : Integrable (Function.uncurry b ∘ Prod.swap) (μ.prod μ) := hint.swap
  refine ⟨?_, ?_, ?_⟩
  · have : Function.uncurry (symK c b) =
        fun p => c * (Function.uncurry b p + (Function.uncurry b ∘ Prod.swap) p) := by
      funext p; rfl
    rw [this]
    exact (hint.add hsw).const_mul c
  · filter_upwards [hb.2.1, hb.2.2, hint.prod_right_ae, hsw.prod_right_ae] with z h1 h2 h3 h4
    have h3' : Integrable (fun z' => b z z') μ := h3
    have h4' : Integrable (fun z' => b z' z) μ := h4
    simp only [symK]
    rw [integral_const_mul, integral_add h3' h4', h1, h2]; simp
  · filter_upwards [hb.2.1, hb.2.2, hint.prod_right_ae, hsw.prod_right_ae] with z h1 h2 h3 h4
    have h3' : Integrable (fun z' => b z z') μ := h3
    have h4' : Integrable (fun z' => b z' z) μ := h4
    simp only [symK]
    rw [integral_const_mul, integral_add h4' h3', h1, h2]; simp

lemma eLpNorm_symK_le {μ : Measure E} [IsProbabilityMeasure μ] {b : E → E → ℝ}
    (hb : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ)) {c : ℝ} (hc : 0 ≤ c)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (Function.uncurry (symK c b)) p (μ.prod μ) ≤
      ENNReal.ofReal c * (2 * eLpNorm (Function.uncurry b) p (μ.prod μ)) := by
  have : Function.uncurry (symK c b) =
      c • (Function.uncurry b + Function.uncurry b ∘ Prod.swap) := by
    funext p
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
    rfl
  rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  gcongr
  refine (eLpNorm_add_le hp).trans (le_of_eq ?_)
  rw [eLpNorm_comp_measurePreserving hb (Measure.measurePreserving_swap), two_mul]

lemma eLpNorm_section_le {μ : Measure E} (f g : E → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun z => c * (f z + g z)) 2 μ ≤
      ENNReal.ofReal c * (eLpNorm f 2 μ + eLpNorm g 2 μ) := by
  have : (fun z => c * (f z + g z)) = c • (f + g) := by funext z; simp [smul_eq_mul]
  rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  gcongr
  exact eLpNorm_add_le (by norm_num)

variable {n : ℕ}

lemma kernelB_symK_le {μ : Measure E} [IsProbabilityMeasure μ] {b : E → E → ℝ}
    (hb : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ)) {c : ℝ} (hc : 0 ≤ c) :
    kernelB (fun _ : Fin n => μ) (fun _ _ => symK c b) ≤
      ENNReal.ofReal c * (2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) := by
  unfold kernelB
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => eLpNorm_symK_le hb hc (by norm_num)

lemma kernelM_symK_le {μ : Measure E} [IsProbabilityMeasure μ] {b : E → E → ℝ}
    (hb : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ)) {c : ℝ} (hc : 0 ≤ c) :
    kernelM (fun _ : Fin n => μ) (fun _ _ => symK c b) ≤
      ENNReal.ofReal c * (2 * eLpNorm (Function.uncurry b) ∞ (μ.prod μ)) := by
  unfold kernelM
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => eLpNorm_symK_le hb hc le_top

lemma kernelL_symK_le {μ : Measure E} [IsProbabilityMeasure μ] (b : E → E → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    kernelL (fun _ : Fin n => μ) (fun _ _ => symK c b) ≤
      ENNReal.ofReal c * (2 * max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
        (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ)) := by
  set row := essSup (fun z => eLpNorm (b z) 2 μ) μ
  set col := essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ
  have hrc : row + col ≤ 2 * max row col := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h1 : essSup (fun z => eLpNorm (symK c b z) 2 μ) μ ≤ ENNReal.ofReal c * (row + col) := by
    calc essSup (fun z => eLpNorm (symK c b z) 2 μ) μ
        ≤ essSup (fun z => ENNReal.ofReal c *
            ((fun z => eLpNorm (b z) 2 μ) + (fun z => eLpNorm (fun z' => b z' z) 2 μ)) z) μ :=
          essSup_mono_ae (Eventually.of_forall fun z =>
            eLpNorm_section_le (b z) (fun z' => b z' z) hc)
      _ = ENNReal.ofReal c * essSup ((fun z => eLpNorm (b z) 2 μ) +
            (fun z => eLpNorm (fun z' => b z' z) 2 μ)) μ := ENNReal.essSup_const_mul
      _ ≤ ENNReal.ofReal c * (row + col) := by gcongr; exact ENNReal.essSup_add_le _ _
  have h2 : essSup (fun z' => eLpNorm (fun z => symK c b z z') 2 μ) μ ≤
      ENNReal.ofReal c * (row + col) := by
    calc essSup (fun z' => eLpNorm (fun z => symK c b z z') 2 μ) μ
        ≤ essSup (fun z => ENNReal.ofReal c *
            ((fun z => eLpNorm (fun z' => b z' z) 2 μ) + (fun z => eLpNorm (b z) 2 μ)) z) μ :=
          essSup_mono_ae (Eventually.of_forall fun z' =>
            eLpNorm_section_le (fun z => b z z') (b z') hc)
      _ = ENNReal.ofReal c * essSup ((fun z => eLpNorm (fun z' => b z' z) 2 μ) +
            (fun z => eLpNorm (b z) 2 μ)) μ := ENNReal.essSup_const_mul
      _ ≤ ENNReal.ofReal c * (col + row) := by gcongr; exact ENNReal.essSup_add_le _ _
      _ = ENNReal.ofReal c * (row + col) := by rw [add_comm]
  unfold kernelL
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
  exact (max_le h1 h2).trans (by gcongr)

/-- `ustat` is `ustatNonident` of the symmetrized kernels on the coordinate projections. -/
lemma ustat_eq_ustatNonident {d N : ℕ} (b : Phase d → Phase d → ℝ) :
    ustat (N := N) b = ustatNonident (fun _ _ => symK ((N : ℝ) / ((N : ℝ) - 1)) b)
      (fun i (z : Config d N) => z i) := by
  funext z
  unfold ustat ustatNonident
  rw [sum_ne_eq_sum_lt (fun p => b (z p.1) (z p.2))]
  simp only [symK, Prod.fst_swap, Prod.snd_swap]
  rw [← Finset.mul_sum, ← mul_assoc]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp

lemma ustat_eq_zero_of_le_one {d N : ℕ} (hN : N ≤ 1) (b : Phase d → Phase d → ℝ) :
    ustat (N := N) b = 0 := by
  funext z
  unfold ustat
  have : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    exact Fin.ext (by have := p.1.isLt; have := p.2.isLt; omega)
  rw [this]; simp

/-- Square-root bound in `ℝ≥0∞`. -/
lemma sqrt_sum_sq_le (x y z : ℝ≥0∞) : (x ^ 2 + y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) ≤ x + y + z := by
  have h : x ^ 2 + y ^ 2 + z ^ 2 ≤ (x + y + z) ^ 2 := by
    simp only [sq]
    calc x * x + y * y + z * z ≤ x * (x + y + z) + y * (x + y + z) + z * (x + y + z) := by
          gcongr
          · exact le_add_right (le_add_right le_rfl)
          · exact le_add_right (le_add_left le_rfl)
          · exact le_add_left le_rfl
      _ = (x + y + z) * (x + y + z) := by ring
  calc (x ^ 2 + y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) ≤ ((x + y + z) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = x + y + z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- eq:moment with explicit constants, kept linear in `j` on the `‖b‖₂` term (used by eq:tail). -/
theorem ustat_moment_le {d N : ℕ} (hN2 : 1 < N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (b : Phase d → Phase d → ℝ) (hb : IsCentered μ μ b) (j : ℕ) (hj : Even j) (hj2 : 2 ≤ j) :
    eLpNorm (ustat (N := N) b) j (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (48 * j) * (4 * eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
        ENNReal.ofReal (Real.sqrt (2 * j)) * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
          (4 * max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
            (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ)) +
        ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹) *
          (4 * eLpNorm (Function.uncurry b) ∞ (μ.prod μ))) := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  set c : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hc2 : c ≤ 2 := by rw [hc, div_le_iff₀ (by linarith)]; linarith
  have hc2' : ENNReal.ofReal c ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hc2
  have hbm : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) := hb.1.1
  set β := eLpNorm (Function.uncurry b) 2 (μ.prod μ)
  set dd := max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
    (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ)
  set mm := eLpNorm (Function.uncurry b) ∞ (μ.prod μ)
  -- apply eq:nonident
  have hind : iIndepFun (fun i (z : Config d N) => z i) (Measure.pi fun _ : Fin N => μ) := by
    have h := iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : Phase d → Phase d))
      (fun _ => aemeasurable_id)
    simpa using h
  have hmain := KineticRiesz.Impl.LemMom.nonident (Measure.pi fun _ : Fin N => μ) N
    (fun i (z : Config d N) => z i) (fun _ => μ) (fun _ _ => symK c b)
    (fun i => measurable_pi_apply i)
    hind
    (fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq)
    (fun _ _ _ => symK_centered hb c) j hj hj2
  rw [← ustat_eq_ustatNonident] at hmain
  refine hmain.trans ?_
  set Bk := kernelB (fun _ : Fin N => μ) (fun _ _ => symK c b)
  set Lk := kernelL (fun _ : Fin N => μ) (fun _ _ => symK c b)
  set Mk := kernelM (fun _ : Fin N => μ) (fun _ _ => symK c b)
  have hB : Bk ≤ 4 * β := (kernelB_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * β) ≤ 2 * (2 * β) := by gcongr
      _ = 4 * β := by rw [← mul_assoc]; norm_num)
  have hL : Lk ≤ 4 * dd := (kernelL_symK_le b hc0).trans (by
    calc ENNReal.ofReal c * (2 * dd) ≤ 2 * (2 * dd) := by gcongr
      _ = 4 * dd := by rw [← mul_assoc]; norm_num)
  have hM : Mk ≤ 4 * mm := (kernelM_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * mm) ≤ 2 * (2 * mm) := by gcongr
      _ = 4 * mm := by rw [← mul_assoc]; norm_num)
  -- rewrite the bracket as a sum of squares
  have hNpos : (0 : ℝ) < N := by linarith
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * j)) * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ)))
  set e : ℝ≥0∞ := ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹)
  have hinvN : ENNReal.ofReal ((N : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hhalf : ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hNpos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hNpos.le]
    norm_num
    rw [Real.rpow_neg_one, hinvN]
  have ha2 : a ^ 2 = 2 * j * (N : ℝ≥0∞)⁻¹ := by
    rw [mul_pow, hhalf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simp
  have he2 : e ^ 2 = (j : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [mul_pow, hinvN, ENNReal.ofReal_natCast, ENNReal.inv_pow]
  have hS : Bk ^ 2 + 2 * j * Lk ^ 2 / N + (j : ℝ≥0∞) ^ 2 * Mk ^ 2 / N ^ 2 =
      Bk ^ 2 + (a * Lk) ^ 2 + (e * Mk) ^ 2 := by
    rw [mul_pow a, mul_pow e, ha2, he2, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hS]
  have hsq := sqrt_sum_sq_le Bk (a * Lk) (e * Mk)
  gcongr
  refine hsq.trans ?_
  gcongr

/-- **lem:stats (b)** (eq:moment). -/
theorem lem_stats_b {d : ℕ} :
    ∀ j : ℕ, Even j → 2 ≤ j → ∃ C_j : ℝ, ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (b : Phase d → Phase d → ℝ), IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) j (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C_j * (eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
          ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * eLpNorm (Function.uncurry b) ∞ (μ.prod μ)) := by
  intro j hj hj2
  set K : ℝ := 1 + Real.sqrt (2 * j) + j with hK
  refine ⟨48 * j * 4 * K, fun N μ _ b hb => ?_⟩
  rcases le_or_gt N 1 with hN1 | hN2
  · rw [ustat_eq_zero_of_le_one hN1]; simp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  set c : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hc2 : c ≤ 2 := by rw [hc, div_le_iff₀ (by linarith)]; linarith
  have hc2' : ENNReal.ofReal c ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hc2
  have hbm : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) := hb.1.1
  set β := eLpNorm (Function.uncurry b) 2 (μ.prod μ)
  set dd := max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
    (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ)
  set mm := eLpNorm (Function.uncurry b) ∞ (μ.prod μ)
  -- apply eq:nonident
  have hind : iIndepFun (fun i (z : Config d N) => z i) (Measure.pi fun _ : Fin N => μ) := by
    have h := iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : Phase d → Phase d))
      (fun _ => aemeasurable_id)
    simpa using h
  have hmain := KineticRiesz.Impl.LemMom.nonident (Measure.pi fun _ : Fin N => μ) N
    (fun i (z : Config d N) => z i) (fun _ => μ) (fun _ _ => symK c b)
    (fun i => measurable_pi_apply i)
    hind
    (fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq)
    (fun _ _ _ => symK_centered hb c) j hj hj2
  rw [← ustat_eq_ustatNonident] at hmain
  refine hmain.trans ?_
  set Bk := kernelB (fun _ : Fin N => μ) (fun _ _ => symK c b)
  set Lk := kernelL (fun _ : Fin N => μ) (fun _ _ => symK c b)
  set Mk := kernelM (fun _ : Fin N => μ) (fun _ _ => symK c b)
  have hB : Bk ≤ 4 * β := (kernelB_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * β) ≤ 2 * (2 * β) := by gcongr
      _ = 4 * β := by rw [← mul_assoc]; norm_num)
  have hL : Lk ≤ 4 * dd := (kernelL_symK_le b hc0).trans (by
    calc ENNReal.ofReal c * (2 * dd) ≤ 2 * (2 * dd) := by gcongr
      _ = 4 * dd := by rw [← mul_assoc]; norm_num)
  have hM : Mk ≤ 4 * mm := (kernelM_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * mm) ≤ 2 * (2 * mm) := by gcongr
      _ = 4 * mm := by rw [← mul_assoc]; norm_num)
  -- rewrite the bracket as a sum of squares
  have hNpos : (0 : ℝ) < N := by linarith
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * j)) * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ)))
  set e : ℝ≥0∞ := ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹)
  have hinvN : ENNReal.ofReal ((N : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hhalf : ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hNpos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hNpos.le]
    norm_num
    rw [Real.rpow_neg_one, hinvN]
  have ha2 : a ^ 2 = 2 * j * (N : ℝ≥0∞)⁻¹ := by
    rw [mul_pow, hhalf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simp
  have he2 : e ^ 2 = (j : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [mul_pow, hinvN, ENNReal.ofReal_natCast, ENNReal.inv_pow]
  have hS : Bk ^ 2 + 2 * j * Lk ^ 2 / N + (j : ℝ≥0∞) ^ 2 * Mk ^ 2 / N ^ 2 =
      Bk ^ 2 + (a * Lk) ^ 2 + (e * Mk) ^ 2 := by
    rw [mul_pow a, mul_pow e, ha2, he2, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hS]
  have hsq := sqrt_sum_sq_le Bk (a * Lk) (e * Mk)
  set KE := ENNReal.ofReal K
  have hK1 : (1 : ℝ≥0∞) ≤ KE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by
      rw [hK]; linarith [Real.sqrt_nonneg (2 * (j : ℝ)), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hKs : ENNReal.ofReal (Real.sqrt (2 * j)) ≤ KE :=
    ENNReal.ofReal_le_ofReal (by rw [hK]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hKj : ENNReal.ofReal (j : ℝ) ≤ KE :=
    ENNReal.ofReal_le_ofReal (by rw [hK]; linarith [Real.sqrt_nonneg (2 * (j : ℝ))])
  have hT : Bk + a * Lk + e * Mk ≤ 4 * KE * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
      ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
    have t1 : Bk ≤ 4 * KE * β := hB.trans (by
      calc 4 * β = 4 * 1 * β := by ring
        _ ≤ 4 * KE * β := by gcongr)
    have t2 : a * Lk ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by
      calc a * Lk ≤ a * (4 * dd) := by gcongr
        _ = 4 * ENNReal.ofReal (Real.sqrt (2 * j)) *
              (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by ring
        _ ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by gcongr
    have t3 : e * Mk ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
      calc e * Mk ≤ e * (4 * mm) := by gcongr
        _ = 4 * ENNReal.ofReal (j : ℝ) * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by ring
        _ ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by gcongr
    calc Bk + a * Lk + e * Mk ≤ 4 * KE * β +
          4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) +
          4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by gcongr
      _ = _ := by ring
  calc ENNReal.ofReal (48 * j) * (Bk ^ 2 + (a * Lk) ^ 2 + (e * Mk) ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (48 * j) * (4 * KE * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
          ENNReal.ofReal ((N : ℝ)⁻¹) * mm)) := by gcongr; exact hsq.trans hT
    _ = ENNReal.ofReal (48 * j * 4 * K) * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
          ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
        have hK0 : 0 ≤ K := by rw [hK]; positivity
        have e1 : ENNReal.ofReal (48 * j * 4 * K) = ENNReal.ofReal (48 * j) * 4 * KE := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * j * 4),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * j)]
          simp [KE]
        rw [e1]
        ring

end KineticRiesz.Impl.LaneB.LemStats
