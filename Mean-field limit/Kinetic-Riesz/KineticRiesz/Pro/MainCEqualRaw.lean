module
public import KineticRiesz.Pro.MainCEqualWindow
public import KineticRiesz.Pro.MainCEqualSplit
public import KineticRiesz.Pro.MainCThreeRow
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

/- Fixed-scale uniform integrability by interpolation. Raising only the force
in the weighted integral avoids differentiating the limiting score. -/
theorem interpolate_power (F D : ℝ≥0∞) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (F * D) ^ (q * (p / (p+q-1))) ≤ F ^ q * D + D ^ p := by
  let a := p / (p+q-1)
  have hd : 0 < p+q-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 0 < a := div_pos hp0 hd
  have hb : 0 < 1-a := sub_pos.mpr ((div_lt_one hd).2 (by linarith))
  have he : a + p * (1-a) = q * a := by unfold a; field_simp; ring
  have h : (F*D)^(q*a) = (F^q * D)^a * (D^p)^(1-a) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (mul_pos hq0 ha).le,
      ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ ha.le (mul_pos hp0 hb).le,he]
  refine h.trans_le ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (show F^q * D ≤ F^q * D + D^p from le_add_right le_rfl) ha.le)
    (ENNReal.rpow_le_rpow (show D^p ≤ F^q * D + D^p from le_add_left le_rfl) hb.le)).trans ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le,show a + (1-a) = 1 by ring,ENNReal.rpow_one]

theorem interpolate_gt_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : 1 < q * (p/(p+q-1)) := by
  rw [← mul_div_assoc,one_lt_div (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]

def raw (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) :=
  velocity U t (x,y)
    (K (x.1-y.1) - KR K χ R (x.1-y.1), K (y.1-x.1) - KR K χ R (y.1-x.1))

theorem raw_le (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (z : Phase d × Phase d) :
    ‖raw K χ R U t z.1 z.2‖ₑ ≤ pairForceSize K χ R z.2.1 z.1.1 * ‖velocity U t z‖ₑ := by
  let v := K (z.1.1-z.2.1) - KR K χ R (z.1.1-z.2.1)
  let w := K (z.2.1-z.1.1) - KR K χ R (z.2.1-z.1.1)
  change ‖velocity U t z (v,w)‖ₑ ≤ (‖v‖ₑ + ‖w‖ₑ) * ‖velocity U t z‖ₑ
  rw [mul_comm,← ofReal_norm,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (((velocity U t z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) (norm_nonneg _)))

theorem raw_meas (hK : Measurable K) (hR : Measurable (KR K χ R))
    (hU : Continuous fun z => U (t,z)) :
    Measurable (Function.uncurry (raw K χ R U t)) := by
  have hm := (hK.sub hR).comp (measurable_fst.fst.sub measurable_snd.fst :
    Measurable (fun z : Phase d × Phase d => z.1.1-z.2.1))
  exact isBoundedBilinearMap_apply.continuous.measurable.comp
    ((velocity_meas hU).prodMk (hm.prodMk (hm.comp measurable_swap)))

theorem raw_bounds {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (hK : Measurable K)
    (hR : Measurable (KR K χ R)) (hU : Continuous fun z => U (t,z))
    {X Y L : ℝ≥0∞} (hX : X ≠ ⊤)
    (h1 : ∀ z : Phase d, ∫⁻ x, pairForceSize K χ R z.1 x.1 * ‖velocity U t (x,z)‖ₑ ∂μ ≤ X)
    (hq' : ∀ z : Phase d, ∫⁻ x, pairForceSize K χ R z.1 x.1 ^ q * ‖velocity U t (x,z)‖ₑ ∂μ ≤ Y)
    (hL : eLpNorm (fun z => ‖velocity U t z‖) (ENNReal.ofReal p) (μ.prod μ) ≤ L) :
    Integrable (Function.uncurry (raw K χ R U t)) (μ.prod μ) ∧
    (∫⁻ z, ‖Function.uncurry (raw K χ R U t) z‖ₑ ∂μ.prod μ) ≤ X ∧
    (∫⁻ z, ‖Function.uncurry (raw K χ R U t) z‖ₑ^(q*(p/(p+q-1))) ∂μ.prod μ) ≤ Y + L^p := by
  have hV := velocity_meas hU
  have hraw := raw_meas hK hR hU
  have hb : (∫⁻ z, ‖Function.uncurry (raw K χ R U t) z‖ₑ ∂μ.prod μ) ≤ X := by
    rw [lintegral_prod_symm _ hraw.enorm.aemeasurable]
    exact (lintegral_mono (fun y => (lintegral_mono (fun x => raw_le K χ R U t (x,y))).trans
      (h1 y))).trans_eq (by simp)
  refine ⟨⟨hraw.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr (hb.trans_lt
    (lt_top_iff_ne_top.mpr hX))⟩,hb,?_⟩
  refine (lintegral_mono (fun z => (ENNReal.rpow_le_rpow (raw_le K χ R U t z)
    (zero_lt_one.trans (interpolate_gt_one hp hq)).le).trans (interpolate_power _ _ hp hq))).trans ?_
  rw [lintegral_add_right _ (hV.enorm.pow_const _)]
  refine add_le_add ?_ ?_
  · have hm : Measurable (fun z : Phase d × Phase d => pairForceSize K χ R z.2.1 z.1.1) := by
      unfold pairForceSize
      exact (((hK.sub hR).comp (measurable_fst.fst.sub measurable_snd.fst)).enorm).add
        (((hK.sub hR).comp (measurable_snd.fst.sub measurable_fst.fst)).enorm)
    rw [lintegral_prod_symm (fun z : Phase d × Phase d => pairForceSize K χ R z.2.1 z.1.1 ^ q * ‖velocity U t z‖ₑ) (((hm.pow_const q).mul hV.enorm).aemeasurable)]
    exact (lintegral_mono hq').trans_eq (by simp)
  · have hm := ENNReal.rpow_le_rpow hL (by linarith : 0 ≤ p)
    rw [mpow hp.le hV.norm] at hm
    simpa only [enorm_norm] using hm

#print axioms raw_bounds
end KineticRiesz.Pro.MainC.Equal
