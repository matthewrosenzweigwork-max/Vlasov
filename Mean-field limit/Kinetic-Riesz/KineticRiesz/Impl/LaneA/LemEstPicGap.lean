module

public import KineticRiesz.Impl.LaneA.LemEstC1Core
public import KineticRiesz.Impl.LaneA.LemEstExpGronwall

/-!
# lem:est LE-8f-1 (author A): forward flow gaps for a field close to the reference field, in exponential envelopes

Generic layer of the LE-8 existence route (Workers/A/notes/LE8_ROUTE.txt, D1/D2 and 8f-1). One forward map
`P u = Y(0,u)` driven by a position field `G` and the reference forward map `Q u = Φ_u` driven by `E`. If the field gap
`G - E` and its Lipschitz constant are at most `a e^{b u}`, then
* the sup gap is `‖P t z - Q t z‖ ≤ a e^{b t} / (b - (1 + AE1))` (`fwd_gap`);
* the Lipschitz gap is `‖(P t w - Q t w) - (P t w' - Q t w')‖ ≤ (1 + AE2) ℓ a e^{b t} / (b - (2 + AE1 + AE2)) ‖w - w'‖`
  (`fwd_lipGap`), given `C^{1,1}` data `AE1, AE2` of `E`, `Lip Q ≤ ℓ` and the smallness `a e^{b T} ≤ 1`.
No a-priori bound is assumed: every curve is continuous on the compact `[0,T]`, hence bounded, and each pair is
handled on its own by `LemEstExpGronwall.exp_gronwall` (index type `Unit`). The pair derivative is split by
`LemEstC1Gap.mixed_deriv_le`, as in `LemEstC1Core.pair_deriv_bound`.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstPicGap

open KineticRiesz KineticRiesz.Impl.LaneA.LemEstC1Gap KineticRiesz.Impl.LaneA.LemEstC1Core

variable {d : ℕ}

/-- **LE-8f-1 (sup gap).** -/
theorem fwd_gap {T AE1 a b : ℝ} {P Q : ℝ → Phase d → Phase d} {G E : ℝ → Pos d → Pos d}
    (hAE1 : 0 ≤ AE1) (ha : 0 ≤ a) (hb : 1 + AE1 < b)
    (hP0 : ∀ z, P 0 z = z) (hQ0 : ∀ z, Q 0 z = z)
    (hP : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => P u z) ((P t z).2, G t (P t z).1) (Icc 0 T) t)
    (hQ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Q u z) ((Q t z).2, E t (Q t z).1) (Icc 0 T) t)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖E t x - E t x'‖ ≤ AE1 * ‖x - x'‖)
    (hW0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x - E t x‖ ≤ a * Real.exp (b * t)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖P t z - Q t z‖ ≤ a * Real.exp (b * t) / (b - (1 + AE1)) := by
  intro t ht z
  have hφ : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => P u z - Q u z)
      (((P u z).2, G u (P u z).1) - ((Q u z).2, E u (Q u z).1)) (Icc 0 T) u :=
    fun u hu => (hP z u hu).sub (hQ z u hu)
  obtain ⟨D0, hD0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun u hu => (hφ u hu).continuousWithinAt)
  refine LemEstExpGronwall.exp_gronwall (ι := Unit) (by linarith) ha hb
    (φ := fun _ u => P u z - Q u z)
    (φ' := fun _ u => ((P u z).2, G u (P u z).1) - ((Q u z).2, E u (Q u z).1))
    (fun _ => by simp only [hP0, hQ0, sub_self]) (fun _ u hu => hφ u hu) (fun _ u hu => hD0 u hu)
    ?_ () t ht
  intro u hu Gb _ hj _
  have he := hj ()
  set e := ‖P u z - Q u z‖ with he_def
  have hX : ‖(P u z).1 - (Q u z).1‖ ≤ e := norm_fst_le (P u z - Q u z)
  have hV : ‖(P u z).2 - (Q u z).2‖ ≤ e := norm_snd_le (P u z - Q u z)
  have h1 := hW0 u hu (P u z).1
  have h2 := hE1 u hu (P u z).1 (Q u z).1
  have h3 : ‖G u (P u z).1 - E u (Q u z).1‖ ≤ a * Real.exp (b * u) + AE1 * e := by
    have := norm_add_le (G u (P u z).1 - E u (P u z).1) (E u (P u z).1 - E u (Q u z).1)
    rw [sub_add_sub_cancel] at this
    have := mul_le_mul_of_nonneg_left hX hAE1
    linarith
  have hexp : 0 ≤ a * Real.exp (b * u) := mul_nonneg ha (Real.exp_pos _).le
  have hAG : AE1 * e ≤ AE1 * Gb := mul_le_mul_of_nonneg_left he hAE1
  have he0 : 0 ≤ e := norm_nonneg _
  rw [Prod.mk_sub_mk]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **LE-8f-1 (Lipschitz gap).** -/
theorem fwd_lipGap {T AE1 AE2 a b ℓ : ℝ} {P Q : ℝ → Phase d → Phase d} {G E : ℝ → Pos d → Pos d}
    {DE : ℝ → Pos d → Pos d →L[ℝ] Pos d}
    (hAE1 : 0 ≤ AE1) (hAE2 : 0 ≤ AE2) (ha : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hb : 3 + AE1 + AE2 ≤ b)
    (hsmall : a * Real.exp (b * T) ≤ 1)
    (hP0 : ∀ z, P 0 z = z) (hQ0 : ∀ z, Q 0 z = z)
    (hP : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => P u z) ((P t z).2, G t (P t z).1) (Icc 0 T) t)
    (hQ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Q u z) ((Q t z).2, E t (Q t z).1) (Icc 0 T) t)
    (hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (DE t x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖DE t x‖ ≤ AE1)
    (hE2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖DE t x - DE t x'‖ ≤ AE2 * ‖x - x'‖)
    (hW0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x - E t x‖ ≤ a * Real.exp (b * t))
    (hW1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x',
      ‖(G t x - E t x) - (G t x' - E t x')‖ ≤ a * Real.exp (b * t) * ‖x - x'‖)
    (hℓ : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖Q t w - Q t w'‖ ≤ ℓ * ‖w - w'‖) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖(P t w - Q t w) - (P t w' - Q t w')‖ ≤
      (1 + AE2) * ℓ * a * Real.exp (b * t) / (b - (2 + AE1 + AE2)) * ‖w - w'‖ := by
  intro t ht
  have hb0 : 0 < b := by linarith
  have hgap := fwd_gap (T := T) hAE1 ha (by linarith) hP0 hQ0 hP hQ
    (fun u hu x x' => lip_of_deriv_bound (hEd u hu) (hE1 u hu) x x') hW0
  -- smallness along `[0,T]`
  have hsm : ∀ u ∈ Icc (0 : ℝ) T, a * Real.exp (b * u) ≤ 1 := fun u hu =>
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hb0.le)) ha).trans
      hsmall
  have hg1 : ∀ u ∈ Icc (0 : ℝ) T, a * Real.exp (b * u) / (b - (1 + AE1)) ≤ a * Real.exp (b * u) :=
    fun u _ => div_le_self (mul_nonneg ha (Real.exp_pos _).le) (by linarith)
  refine lip_of_pairs (D := fun w w' => (P t w - Q t w) - (P t w' - Q t w'))
    (fun w => by simp only [sub_self]) (fun w w' hww => ?_)
  have he : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hww)
  set e := ‖w - w'‖ with he_def
  set VΨ : ℝ → Phase d → Phase d := fun u z => ((z.2, G u z.1) : Phase d) with hVΨ
  set Vf : ℝ → Phase d → Phase d := fun u z => ((z.2, E u z.1) : Phase d) with hVf
  have hφ : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => e⁻¹ • ((P u w - Q u w) - (P u w' - Q u w')))
        (e⁻¹ • ((VΨ u (P u w) - Vf u (Q u w)) - (VΨ u (P u w') - Vf u (Q u w')))) (Icc 0 T) u :=
    fun u hu => (((hP w u hu).sub (hQ w u hu)).sub ((hP w' u hu).sub (hQ w' u hu))).const_smul e⁻¹
  obtain ⟨D0, hD0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun u hu => (hφ u hu).continuousWithinAt)
  have hK : 0 ≤ 2 + AE1 + AE2 := by linarith
  have ha' : 0 ≤ (1 + AE2) * ℓ * a := mul_nonneg (mul_nonneg (by linarith) hℓ0) ha
  refine LemEstExpGronwall.exp_gronwall (ι := Unit) hK ha' (by linarith)
    (φ := fun _ u => e⁻¹ • ((P u w - Q u w) - (P u w' - Q u w')))
    (φ' := fun _ u => e⁻¹ • ((VΨ u (P u w) - Vf u (Q u w)) - (VΨ u (P u w') - Vf u (Q u w'))))
    (fun _ => by simp only [hP0, hQ0, sub_self, smul_zero]) (fun _ u hu => hφ u hu)
    (fun _ u hu => hD0 u hu) ?_ () t ht
  intro u hu Gb _ hj _
  have hm0 := hj ()
  obtain ⟨DV, hDV, hDV1, hDV2⟩ := charVec_deriv (hEd u hu) hAE2 (hE1 u hu) (hE2 u hu)
  set κ := a * Real.exp (b * u) with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg ha (Real.exp_pos _).le
  have hκ : ∀ z z' : Phase d, ‖(VΨ u z - Vf u z) - (VΨ u z' - Vf u z')‖ ≤ κ * ‖z - z'‖ := by
    intro z z'
    have e1 : (VΨ u z - Vf u z) - (VΨ u z' - Vf u z') =
        ((0 : Pos d), (G u z.1 - E u z.1) - (G u z'.1 - E u z'.1)) := by
      simp only [hVΨ, hVf, Prod.mk_sub_mk, sub_self]
    rw [e1, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (hW1 u hu z.1 z'.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (z - z')) hκ0)
  set g := a * Real.exp (b * u) / (b - (1 + AE1)) with hg_def
  have hg : ‖P u w' - Q u w'‖ ≤ g := hgap u hu w'
  have hgκ : g ≤ κ := hg1 u hu
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  have hm := mixed_deriv_le (Vf := Vf u) (VΨ := VΨ u) (DVf := DV) hDV hAE2 hκ0 hDV1 hDV2 hκ
    (p := P u w) (q := Q u w) (p' := P u w') (q' := Q u w') (g := g) (ℓ := ℓ) (e := e) hg (hℓ u hu w w')
  have hs := inv_smul_bound he hm
  have hκ1 : κ ≤ 1 := hsm u hu
  have hα : κ + (1 + AE1) + AE2 * g ≤ 2 + AE1 + AE2 := by
    have : AE2 * g ≤ AE2 * 1 := mul_le_mul_of_nonneg_left (hgκ.trans hκ1) hAE2
    linarith
  have hβ : (κ + AE2 * g) * ℓ ≤ (1 + AE2) * ℓ * a * Real.exp (b * u) := by
    have : AE2 * g ≤ AE2 * κ := mul_le_mul_of_nonneg_left hgκ hAE2
    have h2 : (κ + AE2 * g) * ℓ ≤ (κ + AE2 * κ) * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0
    calc (κ + AE2 * g) * ℓ ≤ (κ + AE2 * κ) * ℓ := h2
      _ = (1 + AE2) * ℓ * a * Real.exp (b * u) := by rw [hκdef]; ring
  refine hs.trans ?_
  have hn0 := norm_nonneg (e⁻¹ • ((P u w - Q u w) - (P u w' - Q u w')))
  have h1 : (κ + (1 + AE1) + AE2 * g) * ‖e⁻¹ • ((P u w - Q u w) - (P u w' - Q u w'))‖ ≤
      (2 + AE1 + AE2) * Gb :=
    mul_le_mul hα hm0 hn0 hK
  linarith

end KineticRiesz.Impl.LaneA.LemEstPicGap
