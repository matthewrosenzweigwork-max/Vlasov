module
public import KineticRiesz.Pro.MainCMidTerms
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac

/-! Replacement of the Jacobians by deterministic matrices,
manuscript lines 2828–2843. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

def posJac (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (u t : ℝ) (z : Phase d) : Pos d →L[ℝ] Pos d :=
  (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    ((fderiv ℝ (flowAt Zf u t) z).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))

theorem posJac_le (A : Phase d →L[ℝ] Phase d) :
    ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))‖ ≤ ‖A‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one _ _ _)
    (norm_nonneg _)).trans ?_
  rw [mul_one]

def jacControl (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ h > (0:ℝ), ∀ u ∈ Icc (max (t-h) 0) t, ∀ z y,
    ‖posJac Zf u t z‖ ≤ C ∧ ‖velJacAt Zf u t z‖ ≤ C * h ∧
    ‖posJac Zf u t z - posJac Zf u t y‖ ≤ C * h * ‖z-y‖ ∧
    ‖velJacAt Zf u t z - velJacAt Zf u t y‖ ≤ C * h ^ 2 * ‖z-y‖

theorem jacControl_exists (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C, jacControl Zf C := by
  obtain ⟨_,_,_,L,hL⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨B,hB,hq⟩ := flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  let C := max (B+1) L
  have hbc : B ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  refine ⟨C,lt_of_lt_of_le (by positivity : 0 < B+1) (le_max_left _ _),?_⟩
  intro t ht h hh u hu z y
  have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
  have haux : |u-t| ≤ h := by
    have := (le_max_left _ _).trans hu.1
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith
  obtain ⟨h₁,h₂,h₃⟩ := hq u hu' t ht z y
  refine ⟨(posJac_le _).trans ((hL u t z).trans (le_max_right _ _)), h₁.trans ?_,?_, h₂.trans ?_⟩
  · gcongr
  · unfold posJac
    rw [← ContinuousLinearMap.comp_sub,← ContinuousLinearMap.sub_comp]
    exact (posJac_le _).trans (h₃.trans (by gcongr))
  · rw [← sq_abs]
    gcongr

theorem shifted_le (z : Phase d) (U : Pos d) {ζ : ℝ} (hζ : ζ ∈ Icc (0:ℝ) 1) :
    ‖shifted z U ζ - z‖ ≤ ‖U‖ := by
  rcases z with ⟨x,v⟩
  simp only [shifted,Prod.mk_sub_mk,sub_self,sub_sub_cancel_left,Prod.norm_mk,norm_zero,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hζ.1]
  exact max_le (norm_nonneg U) (mul_le_of_le_one_left (norm_nonneg U) hζ.2)

variable {C : ℝ}
theorem shiftedV_le (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t)
    (z : Phase d) (U : Pos d) {ζ : ℝ} (hζ : ζ ∈ Icc (0:ℝ) 1) :
    ‖shiftedV Zf t u z U ζ - velJacAt Zf u t z U‖ ≤ C * h ^ 2 * ‖U‖ ^ 2 := by
  have h₀ := hj.1
  have h₁ := (hj.2 t ht h hh u hu (shifted z U ζ) z).2.2.2
  unfold shiftedV
  rw [← sub_apply,sq ‖U‖,← mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_left (shifted_le _ _ hζ) (by positivity))) (norm_nonneg _))


theorem replace_le (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t) (z : Phase d) (U V B Δ D : Pos d) :
    let p := (z.1,z.2-U)
    let J := fderiv ℝ (flowAt Zf u t) p
    ‖(J (U,V-B)).1 + (J (0,Δ-D)).1 - (posJac Zf u t z U + velJacAt Zf u t z V)‖ ≤
      C * h * ‖U‖ ^ 2 + C * h ^ 2 * ‖U‖ * ‖V‖ + C * h * (‖Δ-B‖ + ‖D‖) := by
  intro p J
  have hc := hj.1
  obtain ⟨_,hv,hX,hV⟩ := hj.2 t ht h hh u hu p z
  have hc' : ‖p-z‖ ≤ ‖U‖ := by
    simpa only [shifted,one_smul,p] using shifted_le z U (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [velder_combine]
  let A := posJac Zf u t p - posJac Zf u t z
  let B' := velJacAt Zf u t p - velJacAt Zf u t z
  have hA : ‖A U‖ ≤ C * h * ‖U‖ ^ 2 := by
    rw [sq,← mul_assoc]
    exact (A.le_opNorm U).trans (mul_le_mul_of_nonneg_right
      (hX.trans (mul_le_mul_of_nonneg_left hc' (by positivity))) (norm_nonneg _))
  have hB : ‖B' V‖ ≤ C * h ^ 2 * ‖U‖ * ‖V‖ :=
    (B'.le_opNorm V).trans (mul_le_mul_of_nonneg_right
      (hV.trans (mul_le_mul_of_nonneg_left hc' (by positivity))) (norm_nonneg _))
  have hV' : ‖velJacAt Zf u t p (Δ-B-D)‖ ≤ C * h * (‖Δ-B‖ + ‖D‖) :=
    ((velJacAt Zf u t p).le_opNorm _).trans
      (mul_le_mul hv (norm_sub_le _ _) (norm_nonneg _) (by positivity))
  change ‖posJac Zf u t p U + velJacAt Zf u t p (Δ-B+V-D) - _‖ ≤ _
  have he : posJac Zf u t p U + velJacAt Zf u t p (Δ-B+V-D) -
      (posJac Zf u t z U + velJacAt Zf u t z V) = A U + B' V + velJacAt Zf u t p (Δ-B-D) := by
    simp only [A,B',sub_apply,map_add,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hV')

theorem direction_le (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t) (z : Config d N) (i j : Fin N) :
    let U := fun y => Ushift K χ r₀ M δ H α f Zf Finset.univ y i j t
    let V := Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let B := Bfield K χ r₀ M δ H α f Zf Finset.univ z i j t t
    let v := DeltaK K (f t) z
    let D := ∑ k, vDeriv U z k (v k)
    ‖flowDir K χ r₀ M δ H α f Zf i j t z u + stateDir K χ r₀ M δ H α f Zf i j t z u -
        (posJac Zf u t (z i) (U z) + velJacAt Zf u t (z i) V)‖ ≤
      C * h * ‖U z‖ ^ 2 + C * h ^ 2 * ‖U z‖ * ‖V‖ + C * h * (‖v i-B‖ + ‖D‖) := by
  intro U V B v D
  exact replace_le hj ht hh hu (z i) (U z) V B (v i) D

#print axioms jacControl_exists
#print axioms shiftedV_le
#print axioms direction_le
end Mid
end KineticRiesz.Pro.MainC
