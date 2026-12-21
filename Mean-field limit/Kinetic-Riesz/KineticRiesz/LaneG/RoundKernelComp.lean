module

public import KineticRiesz.LaneG.RoundMatchKernel
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# th:round, node TR6c1 (rev 3 form): kernel calculus for integrating out path variables (source l.7243-7258)

"On a cycle of length `2j`, integrating out the interior variables of the two paths ... Fix the first matching and
expose the second one edge at a time" (l.7246-7256). Exposing one edge `{a,c}` of the second matching either merges
two alternating paths (kernels `A`, `B`) through `k`, or closes a path `K` into a cycle. This file proves, for kernels
`≥ 0` on `(α, P)`:
* `kcomp` (composition), its measurability, row/column marginal bounds (`row_kcomp_le`, `col_kcomp_le`) and the
  Hilbert-Schmidt bound `‖A ∘ B‖²_HS ≤ r_B c_B ‖A‖²_HS` (`hs_kcomp_le`, Schur test, generalising TR6a's step);
* the closing bound `(∫∫ K k)² ≤ ‖K‖²_HS ‖k‖²_HS` (`sq_close_le`);
* the two integrations over `P^{⊗ι}` as `lmarginal` identities: `lmarginal_merge`
  (`∫∫ G A(y_p,y_a) k(y_a,y_c) B(y_c,y_q) dy_a dy_c = G (A∘k∘B)(y_p,y_q)`) and `lmarginal_close`.
Consumer: TR6c2 (sequential exposure over the second matching). Unconditional; Mathlib + staged RoundMatchKernel.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Function
open scoped ENNReal

section KComp

variable {α : Type*} [MeasurableSpace α] (P : Measure α)

/-- Composition of kernels: `kcomp A B x z = ∫ A(x,y) B(y,z) dP(y)`. -/
@[expose] def kcomp (A B : α → α → ℝ≥0∞) : α → α → ℝ≥0∞ := fun x z => ∫⁻ y, A x y * B y z ∂P

variable [SFinite P] {A B : α → α → ℝ≥0∞}

theorem measurable_kcomp (hA : Measurable (uncurry A)) (hB : Measurable (uncurry B)) :
    Measurable (uncurry (kcomp P A B)) := by
  have h1 : Measurable fun q : (α × α) × α => A q.1.1 q.2 :=
    hA.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable fun q : (α × α) × α => B q.2 q.1.2 :=
    hB.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (h1.mul h2).lintegral_prod_right'

/-- Row marginal of a composition. -/
theorem row_kcomp_le (hA : Measurable (uncurry A)) (hB : Measurable (uncurry B)) {a b : ℝ≥0∞}
    (hrA : ∀ x, ∫⁻ y, A x y ∂P ≤ a) (hrB : ∀ y, ∫⁻ z, B y z ∂P ≤ b) (x : α) :
    ∫⁻ z, kcomp P A B x z ∂P ≤ a * b := by
  have hm : Measurable (uncurry fun z y => A x y * B y z) :=
    ((hA.comp measurable_prodMk_left).comp measurable_snd).mul (hB.comp measurable_swap)
  calc ∫⁻ z, kcomp P A B x z ∂P = ∫⁻ y, ∫⁻ z, A x y * B y z ∂P ∂P :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, A x y * ∫⁻ z, B y z ∂P ∂P :=
        lintegral_congr fun y => lintegral_const_mul _ (hB.comp measurable_prodMk_left)
    _ ≤ ∫⁻ y, A x y * b ∂P := lintegral_mono fun y => by gcongr; exact hrB y
    _ = (∫⁻ y, A x y ∂P) * b := lintegral_mul_const _ (hA.comp measurable_prodMk_left)
    _ ≤ a * b := by gcongr; exact hrA x

/-- Column marginal of a composition. -/
theorem col_kcomp_le (hA : Measurable (uncurry A)) (hB : Measurable (uncurry B)) {a b : ℝ≥0∞}
    (hcA : ∀ y, ∫⁻ x, A x y ∂P ≤ a) (hcB : ∀ z, ∫⁻ y, B y z ∂P ≤ b) (z : α) :
    ∫⁻ x, kcomp P A B x z ∂P ≤ a * b := by
  have hm : Measurable (uncurry fun x y => A x y * B y z) :=
    hA.mul ((hB.comp measurable_prodMk_right).comp measurable_snd)
  calc ∫⁻ x, kcomp P A B x z ∂P = ∫⁻ y, ∫⁻ x, A x y * B y z ∂P ∂P :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, (∫⁻ x, A x y ∂P) * B y z ∂P :=
        lintegral_congr fun y => lintegral_mul_const _ (hA.comp measurable_prodMk_right)
    _ ≤ ∫⁻ y, a * B y z ∂P := lintegral_mono fun y => by gcongr; exact hcA y
    _ = a * ∫⁻ y, B y z ∂P := lintegral_const_mul _ (hB.comp measurable_prodMk_right)
    _ ≤ a * b := by gcongr; exact hcB z

/-- Hilbert-Schmidt bound of a composition: `‖A ∘ B‖²_HS ≤ r_B c_B ‖A‖²_HS` (Schur test on `B`). -/
theorem hs_kcomp_le (hA : Measurable (uncurry A)) (hB : Measurable (uncurry B)) {rB cB : ℝ≥0∞}
    (hrB : ∀ y, ∫⁻ z, B y z ∂P ≤ rB) (hcB : ∀ z, ∫⁻ y, B y z ∂P ≤ cB) :
    ∫⁻ x, ∫⁻ z, kcomp P A B x z ^ 2 ∂P ∂P ≤ rB * cB * ∫⁻ x, ∫⁻ y, A x y ^ 2 ∂P ∂P := by
  have hpt : ∀ x z, kcomp P A B x z ^ 2 ≤ cB * ∫⁻ y, B y z * A x y ^ 2 ∂P := by
    intro x z
    have h := sq_lintegral_mul_le P (w := fun y => B y z) (F := fun y => A x y)
      (hB.comp measurable_prodMk_right).aemeasurable (hA.comp measurable_prodMk_left).aemeasurable
    have e : kcomp P A B x z = ∫⁻ y, B y z * A x y ∂P := lintegral_congr fun y => mul_comm _ _
    rw [e]
    exact h.trans (by gcongr; exact hcB z)
  have hpair : ∀ x, Measurable (uncurry fun z y => B y z * A x y ^ 2) := fun x =>
    (hB.comp measurable_swap).mul (((hA.comp measurable_prodMk_left).comp measurable_snd).pow_const 2)
  have hz : ∀ x, Measurable fun z => ∫⁻ y, B y z * A x y ^ 2 ∂P :=
    fun x => (hpair x).lintegral_prod_right'
  have hx : Measurable fun x => ∫⁻ y, A x y ^ 2 ∂P := (hA.pow_const 2).lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ z, kcomp P A B x z ^ 2 ∂P ∂P
      ≤ ∫⁻ x, ∫⁻ z, cB * ∫⁻ y, B y z * A x y ^ 2 ∂P ∂P ∂P :=
        lintegral_mono fun x => lintegral_mono fun z => hpt x z
    _ = ∫⁻ x, cB * ∫⁻ y, (∫⁻ z, B y z ∂P) * A x y ^ 2 ∂P ∂P := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ (hz x), lintegral_lintegral_swap (hpair x).aemeasurable]
        congr 1
        exact lintegral_congr fun y =>
          lintegral_mul_const _ (hB.comp measurable_prodMk_left)
    _ ≤ ∫⁻ x, cB * ∫⁻ y, rB * A x y ^ 2 ∂P ∂P :=
        lintegral_mono fun x => by gcongr with y; exact hrB y
    _ = rB * cB * ∫⁻ x, ∫⁻ y, A x y ^ 2 ∂P ∂P := by
        rw [← lintegral_const_mul _ hx]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul rB (f := fun y => A x y ^ 2)
          ((hA.comp measurable_prodMk_left).pow_const 2)]
        ring

/-- Closing a path by one more edge: `(∫∫ K k)² ≤ ‖K‖²_HS ‖k‖²_HS` (Cauchy-Schwarz on `P ⊗ P`). -/
theorem sq_close_le (hK : Measurable (uncurry A)) (hk : Measurable (uncurry B)) :
    (∫⁻ x, ∫⁻ z, A x z * B x z ∂P ∂P) ^ 2 ≤
      (∫⁻ x, ∫⁻ z, A x z ^ 2 ∂P ∂P) * ∫⁻ x, ∫⁻ z, B x z ^ 2 ∂P ∂P := by
  have p1 : ∫⁻ x, ∫⁻ z, A x z * B x z ∂P ∂P = ∫⁻ p, (uncurry A * uncurry B) p ∂P.prod P :=
    (lintegral_prod _ (hK.mul hk).aemeasurable).symm
  have p2 : ∫⁻ x, ∫⁻ z, A x z ^ 2 ∂P ∂P = ∫⁻ p, uncurry A p ^ 2 ∂P.prod P :=
    (lintegral_prod _ (hK.pow_const 2).aemeasurable).symm
  have p3 : ∫⁻ x, ∫⁻ z, B x z ^ 2 ∂P ∂P = ∫⁻ p, uncurry B p ^ 2 ∂P.prod P :=
    (lintegral_prod _ (hk.pow_const 2).aemeasurable).symm
  rw [p1, p2, p3]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.prod P) (p := 2) (q := 2) Real.HolderConjugate.two_two
    hK.aemeasurable hk.aemeasurable
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ p : α × α, uncurry A p ^ (2 : ℝ) = uncurry A p ^ 2 := fun p => by
    rw [← ENNReal.rpow_natCast]; norm_num
  have e4 : ∀ p : α × α, uncurry B p ^ (2 : ℝ) = uncurry B p ^ 2 := fun p => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [e3, e4] at h
  calc (∫⁻ p, (uncurry A * uncurry B) p ∂P.prod P) ^ 2
      ≤ ((∫⁻ p, uncurry A p ^ 2 ∂P.prod P) ^ (1 / 2 : ℝ) *
          (∫⁻ p, uncurry B p ^ 2 ∂P.prod P) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, e2, e2]

/-- `a² ≤ b²` gives `a ≤ b` in `ℝ≥0∞`. -/
theorem ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.2 (by gcongr))

end KComp

section Marg

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [DecidableEq ι]

/-- Integrating out two labels `a ≠ c`. -/
theorem lmarginal_pair {a c : ι} (hac : a ≠ c) (f : (ι → α) → ℝ≥0∞) (hf : Measurable f) (y : ι → α) :
    (∫⋯∫⁻_{a, c}, f ∂fun _ => P) y = ∫⁻ xa, ∫⁻ xc, f (update (update y a xa) c xc) ∂P ∂P := by
  have ha : a ∉ ({c} : Finset ι) := by simpa using hac
  rw [lmarginal_insert f hf ha]
  simp only [lmarginal_singleton]

/-- Merging two paths through the edge `{a,c}`: integrating out `y_a, y_c` in
`G · A(y_p, y_a) k(y_a, y_c) B(y_c, y_q)` (with `G` free of `y_a, y_c`) gives `G · (A ∘ k ∘ B)(y_p, y_q)`. -/
theorem lmarginal_merge {a c p q : ι} (hac : a ≠ c) (hpa : p ≠ a) (hpc : p ≠ c) (hqa : q ≠ a)
    (hqc : q ≠ c) {G : (ι → α) → ℝ≥0∞} (hG : Measurable G) (hGa : ∀ y x, G (update y a x) = G y)
    (hGc : ∀ y x, G (update y c x) = G y) {A k B : α → α → ℝ≥0∞} (hA : Measurable (uncurry A))
    (hk : Measurable (uncurry k)) (hB : Measurable (uncurry B)) (y : ι → α) :
    (∫⋯∫⁻_{a, c}, (fun y => G y * (A (y p) (y a) * (k (y a) (y c) * B (y c) (y q)))) ∂fun _ => P) y =
      G y * kcomp P (kcomp P A k) B (y p) (y q) := by
  have hm2 : ∀ (i j : ι) {K : α → α → ℝ≥0∞}, Measurable (uncurry K) →
      Measurable fun y : ι → α => K (y i) (y j) := fun i j K hK => by
    have h2 : Measurable (fun y : ι → α => (y i, y j)) := by fun_prop
    exact hK.comp h2
  rw [lmarginal_pair P hac (fun y => G y * (A (y p) (y a) * (k (y a) (y c) * B (y c) (y q))))
    (hG.mul ((hm2 p a hA).mul ((hm2 a c hk).mul (hm2 c q hB))))]
  have hev : ∀ xa xc, G (update (update y a xa) c xc) *
      (A (update (update y a xa) c xc p) (update (update y a xa) c xc a) *
        (k (update (update y a xa) c xc a) (update (update y a xa) c xc c) *
          B (update (update y a xa) c xc c) (update (update y a xa) c xc q))) =
      G y * (A (y p) xa * (k xa xc * B xc (y q))) := by
    intro xa xc
    rw [hGc, hGa, update_self, update_of_ne hac, update_self, update_of_ne hpc, update_of_ne hpa,
      update_of_ne hqc, update_of_ne hqa]
  simp only [hev]
  have hAp : Measurable (A (y p)) := hA.comp measurable_prodMk_left
  have hBq : Measurable fun x => B x (y q) := hB.comp measurable_prodMk_right
  have hin : ∀ xa, Measurable fun xc => A (y p) xa * (k xa xc * B xc (y q)) := fun xa =>
    measurable_const.mul ((hk.comp measurable_prodMk_left).mul hBq)
  have hjoint : Measurable (uncurry fun xa xc => A (y p) xa * (k xa xc * B xc (y q))) :=
    (hAp.comp measurable_fst).mul (hk.mul (hBq.comp measurable_snd))
  calc ∫⁻ xa, ∫⁻ xc, G y * (A (y p) xa * (k xa xc * B xc (y q))) ∂P ∂P
      = ∫⁻ xa, G y * ∫⁻ xc, A (y p) xa * (k xa xc * B xc (y q)) ∂P ∂P :=
        lintegral_congr fun xa => lintegral_const_mul _ (hin xa)
    _ = G y * ∫⁻ xa, ∫⁻ xc, A (y p) xa * (k xa xc * B xc (y q)) ∂P ∂P :=
        lintegral_const_mul _ hjoint.lintegral_prod_right'
    _ = G y * kcomp P (kcomp P A k) B (y p) (y q) := by
        congr 1
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
        refine lintegral_congr fun xc => ?_
        simp only [kcomp]
        rw [← lintegral_mul_const (B xc (y q)) (f := fun xa => A (y p) xa * k xa xc)
          (hAp.mul (hk.comp measurable_prodMk_right))]
        exact lintegral_congr fun xa => by ring

/-- Closing a path through the edge `{a,c}`: integrating out `y_a, y_c` in `G · K(y_a,y_c) k(y_a,y_c)`
gives `G · ∫∫ K k`. -/
theorem lmarginal_close {a c : ι} (hac : a ≠ c) {G : (ι → α) → ℝ≥0∞} (hG : Measurable G)
    (hGa : ∀ y x, G (update y a x) = G y) (hGc : ∀ y x, G (update y c x) = G y)
    {K k : α → α → ℝ≥0∞} (hK : Measurable (uncurry K)) (hk : Measurable (uncurry k)) (y : ι → α) :
    (∫⋯∫⁻_{a, c}, (fun y => G y * (K (y a) (y c) * k (y a) (y c))) ∂fun _ => P) y =
      G y * ∫⁻ x, ∫⁻ z, K x z * k x z ∂P ∂P := by
  have hm2 : ∀ (i j : ι) {K : α → α → ℝ≥0∞}, Measurable (uncurry K) →
      Measurable fun y : ι → α => K (y i) (y j) := fun i j K hK => by
    have h2 : Measurable (fun y : ι → α => (y i, y j)) := by fun_prop
    exact hK.comp h2
  rw [lmarginal_pair P hac (fun y => G y * (K (y a) (y c) * k (y a) (y c)))
    (hG.mul ((hm2 a c hK).mul (hm2 a c hk)))]
  have hev : ∀ xa xc, G (update (update y a xa) c xc) *
      (K (update (update y a xa) c xc a) (update (update y a xa) c xc c) *
        k (update (update y a xa) c xc a) (update (update y a xa) c xc c)) =
      G y * (K xa xc * k xa xc) := by
    intro xa xc
    rw [hGc, hGa, update_self, update_of_ne hac, update_self]
  simp only [hev]
  have hjoint : Measurable (uncurry fun xa xc => K xa xc * k xa xc) := hK.mul hk
  calc ∫⁻ xa, ∫⁻ xc, G y * (K xa xc * k xa xc) ∂P ∂P
      = ∫⁻ xa, G y * ∫⁻ xc, K xa xc * k xa xc ∂P ∂P :=
        lintegral_congr fun xa => lintegral_const_mul _
          ((hK.comp measurable_prodMk_left).mul (hk.comp measurable_prodMk_left))
    _ = G y * ∫⁻ x, ∫⁻ z, K x z * k x z ∂P ∂P := lintegral_const_mul _ hjoint.lintegral_prod_right'

end Marg

end KineticRiesz.Impl.LaneG.Round
