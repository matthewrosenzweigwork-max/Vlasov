module

public import KineticRiesz.Impl.LaneA.ThClassTorusLift

/-!
# th:class TC-17c layer 2 (author A): a `2π`-periodic kernel on the torus

For `B : ℝ^q → ℝ` continuous and `2π`-periodic in each coordinate (the `Function.update` form of the interface):
- `periodic_int`: invariance under `2πℤ^q`;
- `Blift`: the lift to `UnitAddTorus (Fin q)`, `Blift (y mod 1) = B(2πy)` (`Blift_coe`), continuous (`continuous_Blift`,
  via the open quotient map `ℝ^q → (ℝ/ℤ)^q`);
- `mFourierCoeff_Blift`: `B̂(ν) = (2π)^{-q} ∫_{[0,2π]^q} e^{-iν·α} B(α) dα`;
- `norm_mFourierCoeff_Blift_le`: `‖B̂(ν)‖ ≤ |cos-coefficient| + |sin-coefficient|` (the interface's hypothesis form);
- `hasSum_B`: with summable coefficients, `B(β) = ∑_ν B̂(ν) e^{iν·β}` pointwise.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassAliasOp

open KineticRiesz KineticRiesz.Impl.LaneA.ThClassStrip KineticRiesz.Impl.LaneA.ThClassCube

variable {q : ℕ}

theorem update_add_eq_add_single_real (α : Fin q → ℝ) (l : Fin q) (t : ℝ) :
    Function.update α l (α l + t) = α + Pi.single l t := by
  funext i
  rcases eq_or_ne i l with rfl | h
  · simp
  · simp [h]

theorem periodic_one (B : (Fin q → ℝ) → ℝ)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) (l : Fin q) (t : ℤ) :
    ∀ α, B (α + Pi.single l (2 * Real.pi * (t : ℝ))) = B α := by
  refine Int.induction_on t ?_ ?_ ?_
  · intro α; simp
  · intro i ih α
    have h := hper (α + Pi.single l (2 * Real.pi * ((i : ℤ) : ℝ))) l
    rw [update_add_eq_add_single_real, add_assoc, ← Pi.single_add, ih] at h
    convert h using 3
    push_cast
    congr 1
    ring
  · intro i ih α
    have h := hper (α + Pi.single l (2 * Real.pi * ((-(i : ℤ) - 1 : ℤ) : ℝ))) l
    rw [update_add_eq_add_single_real, add_assoc, ← Pi.single_add] at h
    have e : 2 * Real.pi * ((-(i : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(i : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, ih] at h
    exact h.symm

theorem periodic_int (B : (Fin q → ℝ) → ℝ)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) (n : Fin q → ℤ) (α : Fin q → ℝ) :
    B (α + (2 * Real.pi) • fun l => (n l : ℝ)) = B α := by
  classical
  have key : ∀ s : Finset (Fin q), ∀ α, B (α + ∑ l ∈ s, Pi.single l (2 * Real.pi * (n l : ℝ))) = B α := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro α; simp
    | insert a s ha ih =>
        intro α
        rw [Finset.sum_insert ha, add_comm (Pi.single a _), ← add_assoc, periodic_one B hper a (n a), ih]
  have e : (2 * Real.pi) • (fun l => (n l : ℝ)) = ∑ l, Pi.single l (2 * Real.pi * (n l : ℝ)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact key Finset.univ α

/-- A representative in `ℝ^q` of a point of the torus. -/
noncomputable def torusRep (t : UnitAddTorus (Fin q)) : Fin q → ℝ :=
  fun l => (QuotientAddGroup.mk_surjective (t l)).choose

/-- The lift of `B` to the torus. -/
noncomputable def Blift (B : (Fin q → ℝ) → ℝ) (t : UnitAddTorus (Fin q)) : ℂ :=
  (B ((2 * Real.pi) • torusRep t) : ℂ)

theorem Blift_coe (B : (Fin q → ℝ) → ℝ)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) (y : Fin q → ℝ) :
    Blift B (fun l => (y l : AddCircle (1 : ℝ))) = (B ((2 * Real.pi) • y) : ℂ) := by
  unfold Blift
  have hn : ∀ l, ∃ n : ℤ, torusRep (fun l => (y l : AddCircle (1 : ℝ))) l = y l + n := by
    intro l
    have h : ((torusRep (fun l => (y l : AddCircle (1 : ℝ))) l : ℝ) : AddCircle (1 : ℝ)) = (y l : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.mk_surjective ((y l : AddCircle (1 : ℝ)))).choose_spec
    have h0 : ((torusRep (fun l => (y l : AddCircle (1 : ℝ))) l - y l : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h0
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  choose n hn using hn
  have e : (2 * Real.pi) • torusRep (fun l => (y l : AddCircle (1 : ℝ))) =
      (2 * Real.pi) • y + (2 * Real.pi) • fun l => (n l : ℝ) := by
    funext l
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hn l]
    ring
  rw [e, periodic_int B hper]

theorem continuous_Blift (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) : Continuous (Blift B) := by
  have hq : IsOpenQuotientMap (Pi.map fun (_ : Fin q) (y : ℝ) => (y : AddCircle (1 : ℝ))) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  have : Blift B ∘ (Pi.map fun (_ : Fin q) (y : ℝ) => (y : AddCircle (1 : ℝ))) =
      fun y => (B ((2 * Real.pi) • y) : ℂ) := funext fun y => Blift_coe B hper y
  rw [this]
  exact continuous_ofReal.comp (hB.comp (continuous_const_smul _))

/-- The lift as a continuous map. -/
noncomputable def BliftC (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) : C(UnitAddTorus (Fin q), ℂ) :=
  ⟨Blift B, continuous_Blift B hB hper⟩

theorem mFourierCoeff_Blift (B : (Fin q → ℝ) → ℝ)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) (ν : Fin q → ℤ) :
    UnitAddTorus.mFourierCoeff (Blift B) ν =
      ((2 * Real.pi) ^ q)⁻¹ • ∫ α in tbox q,
        Complex.exp (-((∑ j, (ν j : ℝ) * α j : ℝ) : ℂ) * I) • (B α : ℂ) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  have hpt : ∀ y : Fin q → ℝ,
      UnitAddTorus.mFourier (-ν) (fun i => (y i : AddCircle (1 : ℝ))) • Blift B (fun i => (y i : AddCircle (1 : ℝ))) =
        (fun α : Fin q → ℝ => Complex.exp (-((∑ j, (ν j : ℝ) * α j : ℝ) : ℂ) * I) • (B α : ℂ))
          ((2 * Real.pi) • y) := by
    intro y
    rw [mFourier_coe, Blift_coe B hper]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      Complex.ofReal_neg]
  simp_rw [hpt]
  exact integral_unit_box_scale (E := ℂ)
    (fun α : Fin q → ℝ => Complex.exp (-((∑ j, (ν j : ℝ) * α j : ℝ) : ℂ) * I) • (B α : ℂ))

theorem norm_mFourierCoeff_Blift_le (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) (ν : Fin q → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (Blift B) ν‖ ≤
      |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (∑ l, (ν l : ℝ) * α l) * B α| +
        |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (∑ l, (ν l : ℝ) * α l) * B α| := by
  rw [mFourierCoeff_Blift B hper]
  have hθc : Continuous fun α : Fin q → ℝ => ∑ l, (ν l : ℝ) * α l := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hbox : IsCompact (tbox q) := isCompact_univ_pi fun _ => isCompact_Icc
  have hpt : ∀ α : Fin q → ℝ, Complex.exp (-((∑ j, (ν j : ℝ) * α j : ℝ) : ℂ) * I) • (B α : ℂ) =
      ((Real.cos (∑ j, (ν j : ℝ) * α j) * B α : ℝ) : ℂ) - I * ((Real.sin (∑ j, (ν j : ℝ) * α j) * B α : ℝ) : ℂ) := by
    intro α
    rw [smul_eq_mul, show -((∑ j, (ν j : ℝ) * α j : ℝ) : ℂ) * I = ((-(∑ j, (ν j : ℝ) * α j) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  simp only [hpt]
  have hcI : IntegrableOn (fun α : Fin q → ℝ => Real.cos (∑ j, (ν j : ℝ) * α j) * B α) (tbox q) :=
    ((Real.continuous_cos.comp hθc).mul hB).continuousOn.integrableOn_compact hbox
  have hsI : IntegrableOn (fun α : Fin q → ℝ => Real.sin (∑ j, (ν j : ℝ) * α j) * B α) (tbox q) :=
    ((Real.continuous_sin.comp hθc).mul hB).continuousOn.integrableOn_compact hbox
  have h1 : Integrable (fun α : Fin q → ℝ => ((Real.cos (∑ j, (ν j : ℝ) * α j) * B α : ℝ) : ℂ))
      (volume.restrict (tbox q)) := hcI.ofReal
  have h2 : Integrable (fun α : Fin q → ℝ => I * ((Real.sin (∑ j, (ν j : ℝ) * α j) * B α : ℝ) : ℂ))
      (volume.restrict (tbox q)) := hsI.ofReal.const_mul I
  rw [integral_sub h1 h2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  set F := ∫ α in tbox q, Real.cos (∑ j, (ν j : ℝ) * α j) * B α
  set G := ∫ α in tbox q, Real.sin (∑ j, (ν j : ℝ) * α j) * B α
  have hr : 0 < ((2 * Real.pi) ^ q)⁻¹ := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_mul, abs_mul, abs_of_pos hr]
  have : ‖(F : ℂ) - I * (G : ℂ)‖ ≤ |F| + |G| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  nlinarith

/-- Fourier expansion of `B` with summable coefficients. -/
theorem hasSum_B (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α)
    (hsum : Summable (UnitAddTorus.mFourierCoeff (Blift B))) (β : Fin q → ℝ) :
    HasSum (fun ν : Fin q → ℤ => UnitAddTorus.mFourierCoeff (Blift B) ν *
        Complex.exp (I * ∑ l, (((ν l : ℝ) * β l : ℝ) : ℂ))) (B β : ℂ) := by
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := BliftC B hB hper) hsum
    (fun l => ((((2 * Real.pi)⁻¹ • β) l : ℝ) : AddCircle (1 : ℝ)))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hval : BliftC B hB hper (fun l => ((((2 * Real.pi)⁻¹ • β) l : ℝ) : AddCircle (1 : ℝ))) = (B β : ℂ) := by
    change Blift B _ = _
    rw [Blift_coe B hper, smul_inv_smul₀ hpi]
  rw [hval] at h
  convert h using 1
  funext ν
  change _ = UnitAddTorus.mFourierCoeff (Blift B) ν • _
  rw [smul_eq_mul, mFourier_coe]
  congr 2
  rw [mul_comm I]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

end KineticRiesz.Impl.LaneA.ThClassAliasOp
