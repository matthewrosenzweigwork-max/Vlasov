module

public import KineticRiesz.Impl.LaneA.LemEstClose
public import KineticRiesz.Impl.LaneA.LemEstCloseField
public import KineticRiesz.Impl.LaneA.LemEstForce

/-!
# lem:est LE-9b, part 1 assembly core (author A): C⁰ closeness of the comparison flow to a reference flow

For a comparison flow `Ψ` in `IsCompFlow` and a reference flow `Φ` driven by a Lipschitz, bounded field `E_t`
which is the mean field of a Lipschitz, compactly supported density `f_t` transported by `Φ`
(`f_t (Φ_t w) = f₀ w`; for the Vlasov flow of the smooth bump solution, B2), if the cutoff self-force is bounded
by `a` and `a T_* e^{A T_*} < 1` (`A = 1 + L + W Λ fieldConst(R_f + 1)`, constants independent of `Ψ`), then
`‖Φ_t z - Ψ_{i,0,t} z‖ ≤ a t e^{A t}` for all species, times `t ∈ [0, T_*]` and all `z`.

This is the C⁰ part of the source's closeness argument (l.4011-4038: "until E reaches one", then the
characteristic difference Gronwall), in the Lagrangian form of PRD-67 (9b-1): the bootstrap runs over the
support of `f₀` (the gap there controls the support radius of `μ_{j,t}`), and inside it the Gronwall
`LemEstClose.multiFlow_close_of_force_close` runs over all phase points with the uniform field-gap constant of
`LemEstCloseField.compField_sub_ref_le`. Route context: Workers/A/notes/LE9B_ROUTE.txt.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstCloseCore

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Velocity growth of a one-time characteristic flow with a bounded force. -/
theorem oneFlow_vel_le {T B : ℝ} {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ B) (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(Φ t z).2 - z.2‖ ≤ B * t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hd : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => (Φ u' z).2) (E u (Φ u z).1) (Icc 0 T) u := fun u hu =>
    LaneA.charFlow_hasDeriv_snd (Φ := Φ) (F := E) hΦ z hu
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => hB u hu _) h0 ht
  rw [hΦ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  exact h

/-- Time-Lipschitz bound of a one-time characteristic flow with a bounded force. -/
theorem oneFlow_time_lip {T B : ℝ} {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ B) (z : Phase d) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ‖Φ b z - Φ a z‖ ≤ (‖z.2‖ + B * T + B) * |b - a| := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ha 0)
  have hbound : ∀ w ∈ Icc (0 : ℝ) T, ‖((Φ w z).2, E w (Φ w z).1)‖ ≤ ‖z.2‖ + B * T + B := by
    intro w hw
    have h1 := oneFlow_vel_le hΦ0 hΦ hB z hw
    have h2 : ‖(Φ w z).2‖ ≤ ‖z.2‖ + ‖(Φ w z).2 - z.2‖ := by
      have := norm_add_le z.2 ((Φ w z).2 - z.2); simpa using this
    have h3 : B * w ≤ B * T := mul_le_mul_of_nonneg_left hw.2 hB0
    have h4 := hB w hw (Φ w z).1
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by linarith, by linarith [norm_nonneg z.2, mul_nonneg hB0 (hw.1.trans hw.2)]⟩
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => hΦ z u hu) hbound ha hb
  rwa [Real.norm_eq_abs] at h

/-- Two one-time characteristic flows with bounded forces stay a bounded distance apart. -/
theorem oneFlow_gap_bounded {T BE BF : ℝ} {Φ Φ' : ℝ → Phase d → Phase d} {E E' : ℝ → Pos d → Pos d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hΦ0' : ∀ z, Φ' 0 z = z)
    (hΦ' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ' u z) ((Φ' t z).2, E' t (Φ' t z).1) (Icc 0 T) t)
    (hBE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ BE) (hBF : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E' t x‖ ≤ BF)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖Φ t z - Φ' t z‖ ≤ ((BE + BF) * T + (BE + BF)) * T := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hBE0 : 0 ≤ BE := (norm_nonneg _).trans (hBE 0 h0 0)
  have hBF0 : 0 ≤ BF := (norm_nonneg _).trans (hBF 0 h0 0)
  have hbound : ∀ w ∈ Icc (0 : ℝ) T,
      ‖((Φ w z).2, E w (Φ w z).1) - ((Φ' w z).2, E' w (Φ' w z).1)‖ ≤
        (BE + BF) * T + (BE + BF) := by
    intro w hw
    have h1 := oneFlow_vel_le hΦ0 hΦ hBE z hw
    have h2 := oneFlow_vel_le hΦ0' hΦ' hBF z hw
    have h3 : ‖(Φ w z).2 - (Φ' w z).2‖ ≤ ‖(Φ w z).2 - z.2‖ + ‖(Φ' w z).2 - z.2‖ := by
      have := norm_sub_le ((Φ w z).2 - z.2) ((Φ' w z).2 - z.2)
      rwa [sub_sub_sub_cancel_right] at this
    have h4 : (BE + BF) * w ≤ (BE + BF) * T := mul_le_mul_of_nonneg_left hw.2 (by linarith)
    have h5 := norm_sub_le (E w (Φ w z).1) (E' w (Φ' w z).1)
    have h6 := hBE w hw (Φ w z).1
    have h7 := hBF w hw (Φ' w z).1
    have h8 : 0 ≤ (BE + BF) * T := mul_nonneg (by linarith) h0.2
    rw [Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith, by linarith⟩
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hΦ z u hu).sub (hΦ' z u hu)) hbound h0 ht
  simp only [Pi.sub_apply] at h
  rw [hΦ0, hΦ0', sub_self, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  have h9 : 0 ≤ (BE + BF) * T + (BE + BF) := by
    have := mul_nonneg (add_nonneg hBE0 hBF0) h0.2; linarith
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 h9)

/-- **LE-9b (1), inner step.** While every gap on the support of `f₀` stays `≤ 1` on `[0, t']`, the
comparison flows stay within `a u e^{A u}` of the reference flow at every phase point. -/
theorem close_of_support_gap (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {ft : ℝ → Phase d → ℝ}
    {L Λ : ℝ≥0} {Af Rf a D0 : ℝ} (ha : 0 ≤ a)
    (hEL : ∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith L (E t))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 Tst) t)
    (hftm : ∀ t ∈ Icc (0 : ℝ) Tst, Measurable (ft t))
    (hftA : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, |ft t y| ≤ Af)
    (hftR : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hftL : ∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith Λ (ft t))
    (hY : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w, ft t (Φ t w) = f₀ w)
    (hE : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      E t x = (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)))
    (hS : ∀ i x, ‖ζ x • selfForce s q hq N (side i) x‖ ≤ a)
    (hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ D0)
    {t' : ℝ} (ht' : t' ∈ Icc (0 : ℝ) Tst)
    (hgap1 : ∀ i, ∀ u ∈ Icc (0 : ℝ) t', ∀ w, f₀ w ≠ 0 → ‖Ψ i 0 u w - Φ u w‖ ≤ 1) :
    ∀ i, ∀ u ∈ Icc (0 : ℝ) t', ∀ z, ‖Φ u z - Ψ i 0 u z‖ ≤
      a * u * Real.exp ((1 + L + (∑ j, |gridWeight N side j|) * Λ *
        fieldConst d s (max (Rf + 1) Rf)) * u) := by
  have hsub : Icc (0 : ℝ) t' ⊆ Icc 0 Tst := Icc_subset_Icc_right ht'.2
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, ht'.1.trans ht'.2⟩
  set W : ℝ := ∑ j, |gridWeight N side j| with hW
  set K1 : ℝ := W * Λ * fieldConst d s (max (Rf + 1) Rf) with hK1def
  have hK1 : 0 ≤ K1 := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) Λ.2)
    (fieldConst_nonneg hsd _)
  refine LemEstClose.multiFlow_close_of_force_close (n := n) (T := t')
    (F := fun _ => E)
    (F' := fun i u x => ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x)
    (Φ := fun _ => Φ) (Φ' := fun i => Ψ i 0) (L := L) (D0 := D0) hK1 ha
    (fun _ u hu => hEL u (hsub hu)) (fun _ z => hΦ0 z)
    (fun _ z u hu => (hΦ z u (hsub hu)).mono hsub)
    (fun i z => congrFun (hΨ.flow_id i 0 h0T) z)
    (fun i z u hu => (hΨ.flow_ode i z 0 h0T u (hsub hu)).mono hsub)
    (fun i u hu z => hD0 i u (hsub hu) z) ?_
  intro g _ hgg i u hu x
  have huT := hsub hu
  have hR₁ : ∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ Rf + 1 := by
    intro j y hy
    have hyw : Ψ j 0 u (Ψ j u 0 y) = y := by
      have := congrFun (hΨ.flow_comp j u huT 0 h0T u huT) y
      rw [hΨ.flow_id j u huT] at this
      exact this
    have hw : f₀ (Ψ j u 0 y) ≠ 0 := hy
    have h1 := hgap1 j u hu _ hw
    have h2 : ‖Φ u (Ψ j u 0 y)‖ ≤ Rf := hftR u huT _ (by rw [hY u huT]; exact hw)
    rw [← hyw]
    have h3 := norm_add_le (Ψ j 0 u (Ψ j u 0 y) - Φ u (Ψ j u 0 y)) (Φ u (Ψ j u 0 y))
    rw [sub_add_cancel] at h3
    linarith
  have hgap : ∀ j w, ‖Ψ j 0 u w - Φ u w‖ ≤ g u := fun j w => by
    rw [norm_sub_rev]; exact hgg j u hu w
  have hF := LemEstCloseField.compField_sub_ref_le hd hs0 hsd hΨ (gridWeight N side) (hftm u huT)
    (hftA u huT) (hftR u huT) (hftL u huT) (hY u huT) huT hR₁ hgap x
  rw [← hE u huT x, norm_sub_rev] at hF
  have hSx := hS i x
  have e1 : E u x - (ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x) =
      (E u x - compField s f₀ (gridWeight N side) Ψ u x) - ζ x • selfForce s q hq N (side i) x := by
    abel
  have e2 : W * ((Λ * g u) * fieldConst d s (max (Rf + 1) Rf)) = K1 * g u := by
    rw [hK1def]; ring
  show ‖E u x - (ζ x • selfForce s q hq N (side i) x +
    compField s f₀ (gridWeight N side) Ψ u x)‖ ≤ K1 * g u + a
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **LE-9b (1), assembly core.** C⁰ closeness of every comparison flow to the reference flow on the whole
comparison interval.

Constants (PRD-67 P-2): the final bound `a t e^{A t}` and the smallness premise use only `a` (self-force
bound), `L` (Lipschitz constant of `E`), `Λ`, `R_f` (reference density), `W = ∑ |ω_j|` and `T_*`. The per-`Ψ`
force bound `B_F` of `LemEstForce.compForce_bound_lipschitz` enters only the bootstrap step size and the
a-priori bound `D0`, never the conclusion. -/
theorem compFlow_close (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
    {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {ft : ℝ → Phase d → ℝ}
    {L Λ : ℝ≥0} {Af Rf a BE : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ Tst)
    (hEL : ∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith L (E t))
    (hEB : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E t x‖ ≤ BE)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 Tst) t)
    (hftm : ∀ t ∈ Icc (0 : ℝ) Tst, Measurable (ft t))
    (hftA : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, |ft t y| ≤ Af)
    (hftR : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hftL : ∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith Λ (ft t))
    (hY : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w, ft t (Φ t w) = f₀ w)
    (hE : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      E t x = (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)))
    (hS : ∀ i x, ‖ζ x • selfForce s q hq N (side i) x‖ ≤ a)
    (hsmall : a * Tst * Real.exp ((1 + L + (∑ j, |gridWeight N side j|) * Λ *
        fieldConst d s (max (Rf + 1) Rf)) * Tst) < 1) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤
      a * t * Real.exp ((1 + L + (∑ j, |gridWeight N side j|) * Λ *
        fieldConst d s (max (Rf + 1) Rf)) * t) := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  set A : ℝ := 1 + L + (∑ j, |gridWeight N side j|) * Λ * fieldConst d s (max (Rf + 1) Rf) with hAdef
  have hA : 0 ≤ A := by
    have : 0 ≤ (∑ j, |gridWeight N side j|) * Λ * fieldConst d s (max (Rf + 1) Rf) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) Λ.2) (fieldConst_nonneg hsd _)
    have := NNReal.coe_nonneg L
    rw [hAdef]
    linarith
  set c : ℝ := a * Tst * Real.exp (A * Tst) with hcdef
  obtain ⟨LF, BF₀, hF⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  set BF : ℝ := max BF₀ 0 with hBFdef
  have hBF0 : 0 ≤ BF := le_max_right _ _
  have hBF : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ t x‖ ≤ BF :=
    fun i t ht x => ((hF i t ht).2 x).trans (le_max_left _ _)
  have hΨ0 : ∀ i z, Ψ i 0 0 z = z := fun i z => congrFun (hΨ.flow_id i 0 h0T) z
  have hΨode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u => Ψ i 0 u z)
      ((Ψ i 0 t z).2, ζ (Ψ i 0 t z).1 • selfForce s q hq N (side i) (Ψ i 0 t z).1 +
        compField s f₀ (gridWeight N side) Ψ t (Ψ i 0 t z).1) (Icc 0 Tst) t :=
    fun i z t ht => hΨ.flow_ode i z 0 h0T t ht
  have hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z,
      ‖Φ t z - Ψ i 0 t z‖ ≤ ((BE + BF) * Tst + (BE + BF)) * Tst := fun i t ht z =>
    oneFlow_gap_bounded (E' := fun u x => ζ x • selfForce s q hq N (side i) x +
        compField s f₀ (gridWeight N side) Ψ u x) hΦ0 hΦ (hΨ0 i) (hΨode i) hEB (hBF i) z ht
  have inner : ∀ t' ∈ Icc (0 : ℝ) Tst,
      (∀ i, ∀ u ∈ Icc (0 : ℝ) t', ∀ w, f₀ w ≠ 0 → ‖Ψ i 0 u w - Φ u w‖ ≤ 1) →
      ∀ i, ∀ u ∈ Icc (0 : ℝ) t', ∀ z, ‖Φ u z - Ψ i 0 u z‖ ≤ a * u * Real.exp (A * u) :=
    fun t' ht' hgap1 =>
      close_of_support_gap hd hs0 hsd hΨ ha hEL hΦ0 hΦ hftm hftA hftR hftL hY hE hS hD0 ht' hgap1
  have hmono : ∀ u ∈ Icc (0 : ℝ) Tst, a * u * Real.exp (A * u) ≤ c := by
    intro u hu
    have h1 : Real.exp (A * u) ≤ Real.exp (A * Tst) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hA)
    have h2 : a * u ≤ a * Tst := mul_le_mul_of_nonneg_left hu.2 ha
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (mul_nonneg ha hT)
  -- the bootstrap over the support of `f₀`
  have hRf0 : ∀ w, f₀ w ≠ 0 → ‖w‖ ≤ Rf := fun w hw => by
    have := hftR 0 h0T (Φ 0 w) (by rw [hY 0 h0T]; exact hw)
    rwa [hΦ0] at this
  have hBE0 : 0 ≤ BE := (norm_nonneg _).trans (hEB 0 h0T 0)
  set Lg : ℝ := 2 * |Rf| + BF * Tst + BF + BE * Tst + BE with hLg
  have hLg0 : 0 ≤ Lg := by
    have := abs_nonneg Rf
    have := mul_nonneg hBF0 hT
    have := mul_nonneg hBE0 hT
    linarith
  set gap : Fin n × {w : Phase d // f₀ w ≠ 0} → ℝ → ℝ :=
    fun p u => ‖Ψ p.1 0 u p.2.1 - Φ u p.2.1‖ with hgapdef
  have hlip : ∀ p, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ u' ∈ Icc (0 : ℝ) Tst,
      |gap p u - gap p u'| ≤ Lg * |u - u'| := by
    intro p u hu u' hu'
    obtain ⟨i, w, hw⟩ := p
    have hw2 : ‖w.2‖ ≤ |Rf| := (norm_snd_le w).trans ((hRf0 w hw).trans (le_abs_self _))
    have h1 := oneFlow_time_lip (hΨ0 i) (hΨode i) (hBF i) w hu' hu
    have h2 := oneFlow_time_lip hΦ0 hΦ hEB w hu' hu
    have h3 := abs_norm_sub_norm_le (Ψ i 0 u w - Φ u w) (Ψ i 0 u' w - Φ u' w)
    have h4 : (Ψ i 0 u w - Φ u w) - (Ψ i 0 u' w - Φ u' w) =
        (Ψ i 0 u w - Ψ i 0 u' w) - (Φ u w - Φ u' w) := by abel
    rw [h4] at h3
    have h5 := norm_sub_le (Ψ i 0 u w - Ψ i 0 u' w) (Φ u w - Φ u' w)
    have h6 : 0 ≤ |u - u'| := abs_nonneg _
    have h7 : (‖w.2‖ + BF * Tst + BF) * |u - u'| ≤ (|Rf| + BF * Tst + BF) * |u - u'| :=
      mul_le_mul_of_nonneg_right (by linarith) h6
    have h8 : (‖w.2‖ + BE * Tst + BE) * |u - u'| ≤ (|Rf| + BE * Tst + BE) * |u - u'| :=
      mul_le_mul_of_nonneg_right (by linarith) h6
    have e : Lg * |u - u'| = (|Rf| + BF * Tst + BF) * |u - u'| + (|Rf| + BE * Tst + BE) * |u - u'| := by
      rw [hLg]; ring
    show |‖Ψ i 0 u w - Φ u w‖ - ‖Ψ i 0 u' w - Φ u' w‖| ≤ Lg * |u - u'|
    rw [e]
    linarith
  have hzero : ∀ p, gap p 0 ≤ 1 := by
    intro p
    show ‖Ψ p.1 0 0 p.2.1 - Φ 0 p.2.1‖ ≤ 1
    rw [hΨ0, hΦ0, sub_self, norm_zero]
    norm_num
  have himp : ∀ t ∈ Icc (0 : ℝ) Tst, (∀ p, ∀ u ∈ Icc (0 : ℝ) t, gap p u ≤ 1) →
      ∀ p, ∀ u ∈ Icc (0 : ℝ) t, gap p u ≤ c := by
    intro t ht hyp p u hu
    have := inner t ht (fun i u hu w hw => hyp ⟨i, w, hw⟩ u hu) p.1 u hu p.2.1
    show ‖Ψ p.1 0 u p.2.1 - Φ u p.2.1‖ ≤ c
    rw [norm_sub_rev]
    exact this.trans (hmono u ⟨hu.1, hu.2.trans ht.2⟩)
  have hboot := LemEstClose.bootstrap_equi hsmall hLg0 hlip hzero himp
  exact inner Tst ⟨hT, le_rfl⟩ (fun i u hu w hw => (hboot ⟨i, w, hw⟩ u hu).trans hsmall.le)

end KineticRiesz.Impl.LaneA.LemEstCloseCore
