module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# prop:gradient G4: square expansion and conditional factorisation (source l.2519-2531, l.2587-2593)

Generic over a product probability measure `Measure.pi μ` on `ι → E`.
* `resample S Z Y`: coordinates in `S` taken from `Y`, the others from `Z` (copy of `LemMom.merge`,
  LemMom l.647-703; re-proved here to keep the imports narrow).
* `cmean μ S F Z = ∫ F (resample S Z Y) dY`: the conditional mean of `F` given the coordinates outside `S`.
* `integral_mul_cmean`, `integral_mul_factor`: `E[F G] = E[E[F|ℱ] E[G|ℱ]]` when `F` does not read `S₂`, `G` does
  not read `S₁`, `S₁ ∩ S₂ = ∅` (l.2590-2593).
* `integral_sq_sum_le`, `eLpNorm_sum_le`: the square expansion, split into intersecting pairs, disjoint pairs after
  removal (factorised conditional means), and the two removal errors (l.2519-2531, l.2564-2566).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set
open scoped ENNReal

theorem abs_mul_le_of_bdd {a b C D : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D) : |a * b| ≤ C * D := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

section Square

variable {ι E : Type*} [DecidableEq ι]

/-- Resample the coordinates in `S` from `Y`. -/
def resample (S : Finset ι) (Z Y : ι → E) : ι → E := fun l => if l ∈ S then Y l else Z l

theorem resample_of_mem {S : Finset ι} (Z Y : ι → E) {l : ι} (h : l ∈ S) : resample S Z Y l = Y l := by
  simp [resample, h]

theorem resample_of_not_mem {S : Finset ι} (Z Y : ι → E) {l : ι} (h : l ∉ S) : resample S Z Y l = Z l := by
  simp [resample, h]

theorem resample_resample_same (S : Finset ι) (Z Y Y' : ι → E) :
    resample S (resample S Z Y') Y = resample S Z Y := by
  funext l; by_cases h : l ∈ S <;> simp [resample, h]

theorem resample_comm {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) (Z Y Y' : ι → E) :
    resample S₂ (resample S₁ Z Y) Y' = resample S₁ (resample S₂ Z Y') Y := by
  funext l
  by_cases h1 : l ∈ S₁
  · have h2 : l ∉ S₂ := Finset.disjoint_left.1 hS h1
    simp [resample, h1, h2]
  · by_cases h2 : l ∈ S₂ <;> simp [resample, h1, h2]

theorem measurable_resample [MeasurableSpace E] (S : Finset ι) :
    Measurable (fun w : (ι → E) × (ι → E) => resample S w.1 w.2) := by
  refine measurable_pi_iff.mpr fun l => ?_
  by_cases hl : l ∈ S
  · simp only [resample, hl, ite_true]; exact (measurable_pi_apply l).comp measurable_snd
  · simp only [resample, hl, ite_false]; exact (measurable_pi_apply l).comp measurable_fst

variable [Fintype ι] [MeasurableSpace E] (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurePreserving_resample (S : Finset ι) :
    MeasurePreserving (fun w : (ι → E) × (ι → E) => resample S w.1 w.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hg : MeasurePreserving (fun (w : ι → E × E) l =>
      (if l ∈ S then Prod.snd else Prod.fst) (w l))
      (Measure.pi fun l => (μ l).prod (μ l)) (Measure.pi μ) := by
    refine measurePreserving_pi _ _ fun l => ?_
    split_ifs
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hc := hg.comp he.symm
  convert hc using 1
  funext w
  ext l
  by_cases h : l ∈ S <;>
    simp [resample, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- Conditional mean given the coordinates outside `S`. -/
def cmean (S : Finset ι) (F : (ι → E) → ℝ) (Z : ι → E) : ℝ :=
  ∫ Y, F (resample S Z Y) ∂Measure.pi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Defining equation of `cmean` (the def body is not exposed outside this module). -/
theorem cmean_eq (S : Finset ι) (F : (ι → E) → ℝ) (Z : ι → E) :
    cmean μ S F Z = ∫ Y, F (resample S Z Y) ∂Measure.pi μ := by
  simp only [cmean]

theorem measurable_cmean (S : Finset ι) {F : (ι → E) → ℝ} (hF : Measurable F) :
    Measurable (cmean μ S F) := by
  have h : StronglyMeasurable (fun w : (ι → E) × (ι → E) => F (resample S w.1 w.2)) :=
    (hF.comp (measurable_resample S)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem abs_cmean_le (S : Finset ι) {F : (ι → E) → ℝ} {C : ℝ} (hb : ∀ Z, |F Z| ≤ C) (Z : ι → E) :
    |cmean μ S F Z| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
    (f := fun Y => F (resample S Z Y)) (C := C) (Filter.Eventually.of_forall fun Y => hb _)
  simpa [cmean, Real.norm_eq_abs] using h

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem cmean_resample_same (S : Finset ι) (F : (ι → E) → ℝ) (Z Y : ι → E) :
    cmean μ S F (resample S Z Y) = cmean μ S F Z := by
  simp only [cmean, resample_resample_same]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem cmean_resample_of_disjoint {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) {G : (ι → E) → ℝ}
    (hG : ∀ Z Y, G (resample S₁ Z Y) = G Z) (Z Y : ι → E) :
    cmean μ S₂ G (resample S₁ Z Y) = cmean μ S₂ G Z := by
  simp only [cmean]
  congr 1; funext Y'
  rw [resample_comm hS, hG]

omit [DecidableEq ι] in
theorem integrable_of_bdd {F : (ι → E) → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ Z, |F Z| ≤ C) :
    Integrable F (Measure.pi μ) :=
  Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun Z => by simpa [Real.norm_eq_abs] using hb Z)

/-- G4a: `E[F G] = E[E[F | outside S] G]` when `G` does not read `S`. -/
theorem integral_mul_cmean (S : Finset ι) {F G : (ι → E) → ℝ} (hF : Measurable F)
    (hG : Measurable G) {CF CG : ℝ} (hFb : ∀ Z, |F Z| ≤ CF) (hGb : ∀ Z, |G Z| ≤ CG)
    (hGinv : ∀ Z Y, G (resample S Z Y) = G Z) :
    ∫ Z, F Z * G Z ∂Measure.pi μ = ∫ Z, cmean μ S F Z * G Z ∂Measure.pi μ := by
  have hmp := measurePreserving_resample μ S
  have hFG : Measurable (fun Z => F Z * G Z) := hF.mul hG
  have h1 : ∫ Z, F Z * G Z ∂Measure.pi μ =
      ∫ w, F (resample S w.1 w.2) * G (resample S w.1 w.2)
        ∂(Measure.pi μ).prod (Measure.pi μ) := by
    have h := integral_map hmp.measurable.aemeasurable (f := fun Z => F Z * G Z)
      (by rw [hmp.map_eq]; exact hFG.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h
  rw [h1]
  simp only [hGinv]
  have hint : Integrable (fun w : (ι → E) × (ι → E) => F (resample S w.1 w.2) * G w.1)
      ((Measure.pi μ).prod (Measure.pi μ)) := by
    refine Integrable.of_bound
      (((hF.comp (measurable_resample S)).mul (hG.comp measurable_fst)).aestronglyMeasurable)
      (CF * CG) (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFb _) (hGb _) (abs_nonneg _) ((abs_nonneg _).trans (hFb w.1))
  rw [integral_prod _ hint]
  congr 1; funext Z
  simp only [cmean]
  rw [integral_mul_const]

/-- G4b (l.2590-2593): conditional factorisation. -/
theorem integral_mul_factor {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) {F G : (ι → E) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hFb : ∀ Z, |F Z| ≤ CF)
    (hGb : ∀ Z, |G Z| ≤ CG) (hFinv : ∀ Z Y, F (resample S₂ Z Y) = F Z)
    (hGinv : ∀ Z Y, G (resample S₁ Z Y) = G Z) :
    ∫ Z, F Z * G Z ∂Measure.pi μ =
      ∫ Z, cmean μ S₁ F Z * cmean μ S₂ G Z ∂Measure.pi μ := by
  have e1 : ∫ Z, F Z * G Z ∂Measure.pi μ = ∫ Z, G Z * F Z ∂Measure.pi μ := by
    congr 1; funext Z; ring
  rw [e1, integral_mul_cmean μ S₂ hG hF hGb hFb hFinv]
  have e2 : ∫ Z, cmean μ S₂ G Z * F Z ∂Measure.pi μ =
      ∫ Z, F Z * cmean μ S₂ G Z ∂Measure.pi μ := by
    congr 1; funext Z; ring
  rw [e2, integral_mul_cmean μ S₁ hF (measurable_cmean μ S₂ hG) hFb (abs_cmean_le μ S₂ hGb)
    (cmean_resample_of_disjoint μ hS hGinv)]


omit [Fintype ι] [MeasurableSpace E] in
/-- The label set of a pair. -/
def pairSet (p : ι × ι) : Finset ι := {p.1, p.2}

omit [Fintype ι] [MeasurableSpace E] in
theorem mem_pairSet {p : ι × ι} {a : ι} : a ∈ pairSet p ↔ a = p.1 ∨ a = p.2 := by
  simp [pairSet]

omit [Fintype ι] [MeasurableSpace E] in
theorem card_pairSet_le (p : ι × ι) : (pairSet p).card ≤ 2 := by
  unfold pairSet
  exact (Finset.card_insert_le _ _).trans (by simp)

omit [DecidableEq ι] in
/-- G4c: square expansion. -/
theorem integral_sq_sum_eq (Pr : Finset (ι × ι)) {g : ι × ι → (ι → E) → ℝ}
    (hg : ∀ p ∈ Pr, Measurable (g p)) {C : ℝ} (hgb : ∀ p ∈ Pr, ∀ Z, |g p Z| ≤ C) :
    ∫ Z, (∑ p ∈ Pr, g p Z) ^ 2 ∂Measure.pi μ =
      ∑ p ∈ Pr, ∑ q ∈ Pr, ∫ Z, g p Z * g q Z ∂Measure.pi μ := by
  have hint : ∀ p ∈ Pr, ∀ q ∈ Pr, Integrable (fun Z => g p Z * g q Z) (Measure.pi μ) :=
    fun p hp q hq => integrable_of_bdd μ ((hg p hp).mul (hg q hq))
      (fun Z => abs_mul_le_of_bdd (hgb p hp Z) (hgb q hq Z))
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun p hp => integrable_finsetSum _ (fun q hq => hint p hp q hq))]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (fun q hq => hint p hp q hq)]

/-- G4d: one disjoint pair of pairs, after removal (`mp` does not read `q`'s labels, `mq` not `p`'s). -/
theorem disjoint_term {p q : ι × ι} (hpq : Disjoint (pairSet p) (pairSet q))
    {gp gq mp mq : (ι → E) → ℝ} (hgp : Measurable gp) (hgq : Measurable gq) (hmp : Measurable mp)
    (hmq : Measurable mq) {C : ℝ} (hgpb : ∀ Z, |gp Z| ≤ C) (hgqb : ∀ Z, |gq Z| ≤ C)
    (hmpb : ∀ Z, |mp Z| ≤ C) (hmqb : ∀ Z, |mq Z| ≤ C)
    (hmpi : ∀ Z Y, mp (resample (pairSet q) Z Y) = mp Z)
    (hmqi : ∀ Z Y, mq (resample (pairSet p) Z Y) = mq Z) :
    ∫ Z, gp Z * gq Z ∂Measure.pi μ ≤
      (∫ Z, cmean μ (pairSet p) mp Z ^ 2 ∂Measure.pi μ +
        ∫ Z, cmean μ (pairSet q) mq Z ^ 2 ∂Measure.pi μ) / 2 +
      |∫ Z, (gp Z - mp Z) * gq Z ∂Measure.pi μ| + |∫ Z, mp Z * (gq Z - mq Z) ∂Measure.pi μ| := by
  have i1 : Integrable (fun Z => mp Z * mq Z) (Measure.pi μ) :=
    integrable_of_bdd μ (hmp.mul hmq) (fun Z => abs_mul_le_of_bdd (hmpb Z) (hmqb Z))
  have b2 : ∀ Z, |gp Z - mp Z| ≤ C + C := fun Z => (abs_sub _ _).trans (add_le_add (hgpb Z) (hmpb Z))
  have b3 : ∀ Z, |gq Z - mq Z| ≤ C + C := fun Z => (abs_sub _ _).trans (add_le_add (hgqb Z) (hmqb Z))
  have i2 : Integrable (fun Z => (gp Z - mp Z) * gq Z) (Measure.pi μ) :=
    integrable_of_bdd μ ((hgp.sub hmp).mul hgq) (fun Z => abs_mul_le_of_bdd (b2 Z) (hgqb Z))
  have i3 : Integrable (fun Z => mp Z * (gq Z - mq Z)) (Measure.pi μ) :=
    integrable_of_bdd μ (hmp.mul (hgq.sub hmq)) (fun Z => abs_mul_le_of_bdd (hmpb Z) (b3 Z))
  have split : ∫ Z, gp Z * gq Z ∂Measure.pi μ =
      ∫ Z, mp Z * mq Z ∂Measure.pi μ + ∫ Z, (gp Z - mp Z) * gq Z ∂Measure.pi μ +
        ∫ Z, mp Z * (gq Z - mq Z) ∂Measure.pi μ := by
    have e : (fun Z => gp Z * gq Z) =
        fun Z => (mp Z * mq Z + (gp Z - mp Z) * gq Z) + mp Z * (gq Z - mq Z) := by
      funext Z; ring
    have i12 : Integrable (fun Z => mp Z * mq Z + (gp Z - mp Z) * gq Z) (Measure.pi μ) := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2]
  have fac := integral_mul_factor μ hpq hmp hmq hmpb hmqb hmpi hmqi
  have cp := measurable_cmean μ (pairSet p) hmp
  have cq := measurable_cmean μ (pairSet q) hmq
  have cpb := abs_cmean_le μ (pairSet p) hmpb
  have cqb := abs_cmean_le μ (pairSet q) hmqb
  have isq : ∀ {m : (ι → E) → ℝ}, Measurable m → (∀ Z, |m Z| ≤ C) →
      Integrable (fun Z => m Z ^ 2) (Measure.pi μ) := fun {m} hm hb =>
    integrable_of_bdd μ (hm.pow_const 2) (C := C * C) (fun Z => by
      rw [sq]; exact abs_mul_le_of_bdd (hb Z) (hb Z))
  have amgm : ∫ Z, cmean μ (pairSet p) mp Z * cmean μ (pairSet q) mq Z ∂Measure.pi μ ≤
      (∫ Z, cmean μ (pairSet p) mp Z ^ 2 ∂Measure.pi μ +
        ∫ Z, cmean μ (pairSet q) mq Z ^ 2 ∂Measure.pi μ) / 2 := by
    rw [← integral_add (isq cp cpb) (isq cq cqb), ← integral_div]
    refine integral_mono (integrable_of_bdd μ (cp.mul cq)
      (fun Z => abs_mul_le_of_bdd (cpb Z) (cqb Z))) (((isq cp cpb).add (isq cq cqb)).div_const 2)
      fun Z => ?_
    have := two_mul_le_add_sq (cmean μ (pairSet p) mp Z) (cmean μ (pairSet q) mq Z)
    linarith
  rw [split, fac]
  linarith [le_abs_self (∫ Z, (gp Z - mp Z) * gq Z ∂Measure.pi μ),
    le_abs_self (∫ Z, mp Z * (gq Z - mq Z) ∂Measure.pi μ)]

/-- G4e: the square of a pair sum, split into intersecting pairs (`A`), factorised conditional means of
disjoint pairs after removal (`Mm` each), and the removal errors (`R`). -/
theorem integral_sq_sum_le (Pr : Finset (ι × ι)) (g : ι × ι → (ι → E) → ℝ)
    (gm : ι × ι → ι × ι → (ι → E) → ℝ) (C : ℝ) (hg : ∀ p ∈ Pr, Measurable (g p))
    (hgb : ∀ p ∈ Pr, ∀ Z, |g p Z| ≤ C)
    (hgm : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) → Measurable (gm p q))
    (hgmb : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) → ∀ Z, |gm p q Z| ≤ C)
    (hinv : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) →
      ∀ Z Y, gm p q (resample (pairSet q) Z Y) = gm p q Z)
    (A Mm R : ℝ) (hMm : 0 ≤ Mm)
    (hA : ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
      |∫ Z, g p Z * g q Z ∂Measure.pi μ| ≤ A)
    (hM : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) →
      ∫ Z, cmean μ (pairSet p) (gm p q) Z ^ 2 ∂Measure.pi μ ≤ Mm)
    (hR : ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
      (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
        |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|) ≤ R) :
    ∫ Z, (∑ p ∈ Pr, g p Z) ^ 2 ∂Measure.pi μ ≤ A + (Pr.card : ℝ) ^ 2 * Mm + R := by
  rw [integral_sq_sum_eq μ Pr hg hgb]
  have key : ∀ p ∈ Pr, ∑ q ∈ Pr, ∫ Z, g p Z * g q Z ∂Measure.pi μ ≤
      ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Z, g p Z * g q Z ∂Measure.pi μ| + (Pr.card : ℝ) * Mm +
        ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
            |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|) := by
    intro p hp
    rw [← Finset.sum_filter_add_sum_filter_not Pr (fun q => Disjoint (pairSet p) (pairSet q))]
    have h1 : ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
        ∫ Z, g p Z * g q Z ∂Measure.pi μ ≤ ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Z, g p Z * g q Z ∂Measure.pi μ| := Finset.sum_le_sum fun q _ => le_abs_self _
    have h2 : ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
        ∫ Z, g p Z * g q Z ∂Measure.pi μ ≤ ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (Mm + (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
            |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq, hd⟩ := Finset.mem_filter.1 hq
      have hd' : Disjoint (pairSet q) (pairSet p) := hd.symm
      have t := disjoint_term μ hd (hg p hp) (hg q hq) (hgm p hp q hq hd) (hgm q hq p hp hd')
        (hgb p hp) (hgb q hq) (hgmb p hp q hq hd) (hgmb q hq p hp hd') (hinv p hp q hq hd)
        (hinv q hq p hp hd')
      have m1 := hM p hp q hq hd
      have m2 := hM q hq p hp hd'
      linarith
    have h3 : ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
        (Mm + (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
          |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|)) ≤ (Pr.card : ℝ) * Mm +
        ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
            |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ((Pr.filter (fun q => Disjoint (pairSet p) (pairSet q))).card : ℝ) ≤ Pr.card := by
        exact_mod_cast Finset.card_filter_le _ _
      nlinarith
    linarith
  calc ∑ p ∈ Pr, ∑ q ∈ Pr, ∫ Z, g p Z * g q Z ∂Measure.pi μ
      ≤ ∑ p ∈ Pr, (∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Z, g p Z * g q Z ∂Measure.pi μ| + (Pr.card : ℝ) * Mm +
        ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Z, (g p Z - gm p q Z) * g q Z ∂Measure.pi μ| +
            |∫ Z, gm p q Z * (g q Z - gm q p Z) ∂Measure.pi μ|)) := Finset.sum_le_sum key
    _ ≤ A + (Pr.card : ℝ) ^ 2 * Mm + R := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      nlinarith

end Square

/-- `L²` norm from the integral of the square (bounded measurable functions). -/
theorem eLpNorm_two_le_of_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) {B : ℝ}
    (hB : ∫ x, F x ^ 2 ∂ν ≤ B) : eLpNorm F 2 ν ≤ ENNReal.ofReal (Real.sqrt B) := by
  have hm : MemLp F 2 ν := MemLp.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  apply ENNReal.ofReal_le_ofReal
  have e : (fun a => ‖F a‖ ^ (2 : ℝ≥0∞).toReal) = fun a => F a ^ 2 := by
    funext a
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hB

section Count

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem card_filter_not_disjoint_le (p : ι × ι) (F : Finset (ι × ι))
    (hF : ∀ q ∈ F, ¬ Disjoint (pairSet p) (pairSet q)) :
    F.card ≤ 4 * Fintype.card ι := by
  have hS : (pairSet p).card ≤ 2 := card_pairSet_le p
  have hsub : F ⊆ (pairSet p ×ˢ (Finset.univ : Finset ι)) ∪
      ((Finset.univ : Finset ι) ×ˢ pairSet p) := by
    intro q hq
    obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 (hF q hq)
    have : a = q.1 ∨ a = q.2 := mem_pairSet.1 haq
    rcases this with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨ha, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩)
  calc F.card ≤ ((pairSet p ×ˢ (Finset.univ : Finset ι)) ∪ ((Finset.univ : Finset ι) ×ˢ pairSet p)).card :=
        Finset.card_le_card hsub
    _ ≤ (pairSet p ×ˢ (Finset.univ : Finset ι)).card + ((Finset.univ : Finset ι) ×ˢ pairSet p).card :=
        Finset.card_union_le _ _
    _ = 2 * ((pairSet p).card * Fintype.card ι) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ]; ring
    _ ≤ 2 * (2 * Fintype.card ι) := by gcongr
    _ = 4 * Fintype.card ι := by ring

/-- **G5 count (l.2546-2550).** Intersecting pairs: at most `4 |ι|` partners per pair, of which at most two
(`q = p`, `q = p.swap`) share both labels. -/
theorem sum_intersecting_le (Pr : Finset (ι × ι)) (G : ι × ι → ι × ι → ℝ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂)
    (h₁ : ∀ p ∈ Pr, ∀ q ∈ Pr, ¬ Disjoint (pairSet p) (pairSet q) → q ≠ p → q ≠ p.swap → G p q ≤ B₁)
    (h₂ : ∀ p ∈ Pr, ∀ q ∈ Pr, (q = p ∨ q = p.swap) → G p q ≤ B₂) :
    ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)), G p q ≤
      (Pr.card : ℝ) * (4 * Fintype.card ι * B₁ + 2 * B₂) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  set F := Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)) with hFd
  have hpt : ∀ q ∈ F, G p q ≤ B₁ + if (q = p ∨ q = p.swap) then B₂ else 0 := by
    intro q hq
    obtain ⟨hqP, hqD⟩ := Finset.mem_filter.1 hq
    by_cases hs : q = p ∨ q = p.swap
    · simp only [hs, ↓reduceIte]; linarith [h₂ p hp q hqP hs]
    · simp only [hs, ↓reduceIte]; push Not at hs; linarith [h₁ p hp q hqP hqD hs.1 hs.2]
  have hcard : F.card ≤ 4 * Fintype.card ι :=
    card_filter_not_disjoint_le p F (fun q hq => (Finset.mem_filter.1 hq).2)
  have hite : ∑ q ∈ F, (if (q = p ∨ q = p.swap) then B₂ else 0) ≤ 2 * B₂ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : F.filter (fun q => q = p ∨ q = p.swap) ⊆ {p, p.swap} := by
      intro q hq
      rcases (Finset.mem_filter.1 hq).2 with rfl | rfl <;> simp
    have hc : ((F.filter (fun q => q = p ∨ q = p.swap)).card : ℝ) ≤ 2 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      simp only [Finset.card_singleton] at this
      exact_mod_cast this
    nlinarith
  calc ∑ q ∈ F, G p q ≤ ∑ q ∈ F, (B₁ + if (q = p ∨ q = p.swap) then B₂ else 0) :=
        Finset.sum_le_sum hpt
    _ = F.card * B₁ + ∑ q ∈ F, (if (q = p ∨ q = p.swap) then B₂ else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Fintype.card ι : ℕ) * B₁ + 2 * B₂ := by
        gcongr
    _ = 4 * Fintype.card ι * B₁ + 2 * B₂ := by push_cast; ring

end Count

/-- `|∫ f g| ≤ (∫⁻ |f| |g|).toReal`, the form in which the pair bounds are fed to `integral_sq_sum_le`. -/
theorem abs_integral_mul_le_toReal {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) :
    |∫ x, f x * g x ∂μ| ≤ (∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| ∂μ).toReal := by
  have h := norm_integral_le_lintegral_norm (μ := μ) (fun x => f x * g x)
  simp only [Real.norm_eq_abs, abs_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _)]

end KineticRiesz.Impl.LaneC.PropGradientAux
