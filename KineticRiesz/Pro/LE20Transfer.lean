module

public import KineticRiesz.Pro.LE20Hit
public import KineticRiesz.Pro.LE20TransferArith

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

variable {d n q : ℕ} {s : ℝ} {hq : 2 * q ≤ d} {f₀ h : Phase d → ℝ}
  {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {t : ℝ}

theorem le20_transfer (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {c Cg Ck M a b p : ℝ} (hbump : BumpWith q hq c h f₀)
    (ht : t ∈ Icc (0 : ℝ) Tst) (i j : Fin n) (hM : 0 ≤ M) (hCk : 0 ≤ Ck) (hCg : 0 ≤ Cg)
    (hb : 0 < b) (htb : t + Real.sqrt b ≤ Tst)
    (K G : Phase d → Phase d → ℝ) (hK0 : ∀ z z', 0 ≤ K z z') :
    let f := compDens f₀ Ψ i t
    let g := compDens f₀ Ψ j t
    let F := le20Weight q hq a f g
    let I := le20Hit q hq Ψ i j t Tst b
    let cu := fun u : ℝ => ENNReal.ofReal (le20Cg c M Ck Cg * b ^ (-a) * (1 + u / b))
    (∀ z, f z ≤ M) → (∀ z, g z ≤ M) →
    (∀ᵐ x ∂((volume : Measure (Phase d)).prod (volume : Measure (Phase d))),
      ¬(0 < f x.1 ∧ gridDist q hq x.1.1 x.2.1 = 0 ∧ 0 < g x.2)) →
    (∀ z z', 0 < f z → 0 < g z' → 0 < gridDist q hq z.1 z'.1 →
      K z z' ≤ Ck * (1 + gridDist q hq z.1 z'.1 ^ (-a))) →
    (∀ z z', 0 < f z → 0 < g z' → ENNReal.ofReal (G z z') ≤
      ∫⁻ u in Ioc 0 (Real.sqrt b), ENNReal.ofReal
        (Cg * b ^ (-a) * (1 + (h (Ψ i t 0 z))⁻¹ ^ 3 + (h (Ψ j t 0 z'))⁻¹ ^ 3) *
          ((1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2*b then 1 else 0) + b ^ p)))) →
    (∫⁻ x, ENNReal.ofReal (K x.1 x.2 * G x.1 x.2) ∂((densMeas f).prod (densMeas g))) ≤
      ∫⁻ z', ∫⁻ z, F z z' * (∫⁻ u in Ioc 0 (Real.sqrt b), cu u * (I u z z' + ENNReal.ofReal (b ^ p))) := by
  intro f g F I cu hfM hgM hD hK hG
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hf : Measurable f := (hreg i t ht).1.continuous.measurable
  have hg : Measurable g := (hreg j t ht).1.continuous.measurable
  have hmF : Measurable (fun x : Phase d × Phase d => F x.1 x.2) := le20Weight_meas q hq a hf hg
  have hmI : Measurable (fun p : ℝ × Phase d × Phase d => I p.1 p.2.1 p.2.2) :=
    le20Hit_meas hΨ ht i j b
  have hmcu : Measurable cu := by unfold cu; fun_prop
  have hm : Measurable (fun x : Phase d × Phase d => F x.1 x.2 *
      (∫⁻ u in Ioc 0 (Real.sqrt b), cu u * (I u x.1 x.2 + ENNReal.ofReal (b ^ p)))) := by
    have hm' : Measurable (fun x : ℝ × Phase d × Phase d =>
        cu x.1 * (I x.1 x.2.1 x.2.2 + ENNReal.ofReal (b ^ p))) :=
      (hmcu.comp measurable_fst).mul (hmI.add measurable_const)
    exact hmF.mul hm'.lintegral_prod_left'
  rw [lintegral_prod_densMeas hf hg, ← lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hD] with x hx
  by_cases hfx : 0 < f x.1
  · by_cases hgx : 0 < g x.2
    · have hDx := lt_of_le_of_ne (gridDist_nonneg q hq x.1.1 x.2.1) (fun h => hx ⟨hfx, h.symm, hgx⟩)
      have hc := (bump_c_pos hbump).le
      have hxi := hpos_of_compDens_pos hbump hfx
      have hxj := hpos_of_compDens_pos hbump hgx
      have hw := le20_absorb hc hM ((hbump.2.2.1 _).trans (ite_eq_left hxi)) ((hbump.2.2.1 _).trans (ite_eq_left hxj))
        hxi hxj (hfM x.1) (hgM x.2)
      have hF : F x.1 x.2 = ENNReal.ofReal (1 + gridDist q hq x.1.1 x.2.1 ^ (-a)) := ite_eq_left ⟨hfx, hgx⟩
      simp only [hF, ENNReal.ofReal_mul (hK0 _ _), ← mul_assoc]
      refine le_trans (mul_le_mul_right (hG _ _ hfx hgx) _) ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      have hcl : max t (min (t + u) Tst) = t + u :=
        by rw [min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
      let J : ℝ := if gridDist q hq (Ψ i t (t+u) x.1).1 (Ψ j t (t+u) x.2).1 ≤ 2*b then 1 else 0
      have hJ : 0 ≤ J := by unfold J; split <;> norm_num
      have hI : I u x.1 x.2 = ENNReal.ofReal J := by
        unfold I le20Hit J
        rw [hcl]
        split <;> simp
      rw [hI]
      exact le20_transfer_arith hfx hgx (hK0 _ _) hDx hb hu.1 hJ hM hc hCk hCg hw (hK _ _ hfx hgx hDx)
    · simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hgx)]
  · simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hfx)]

end

end KineticRiesz.Impl.LaneP.LemEst
