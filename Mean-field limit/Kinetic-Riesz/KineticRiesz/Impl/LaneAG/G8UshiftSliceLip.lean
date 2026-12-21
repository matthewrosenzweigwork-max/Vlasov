module

public import KineticRiesz.Impl.LaneC.ShiftsUD
public import KineticRiesz.Impl.LaneC.PropGradientFineShift
public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2

/-!
# prop:gradient G8 leaf `g8_ushift_slice_lip` (lane AG)

Sup bound and velocity-slice Lipschitz bound of the shift `U_a^{ab}` as a function of its own endpoint
`a`: the `U`-twin of `fine_shift_lip` (PropGradientFineShift) for `Ushift`.

Proof. Only the sources `src.filter (k ≠ a ∧ k ≠ b)` enter `Ushift` (`Bfield`), so the good event is
assumed on that filtered set; it is unchanged by updating the label `a` (`goodEvent_update_of_notMem`).
`Ushift_norm_le` gives `‖U‖ ≤ C`; `Ushift_blk_sum` gives, at every configuration `update Z a (x, v)`, a
derivative `D` in the own label with `Σ_k (H‖D_k∘inl‖ + ‖D_k∘inr‖) ≤ C N^{-δ/4}`, hence `CalmV` of
`v ↦ U(update Z a (x, v))` at every point with constant `≤ (C+1) N^{-δ/4}`
(`calmV_of_hasFDerivAt`, `ε = N^{-δ/4}`), and `norm_sub_le_of_calm` gives the Lipschitz bound along the line.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneAG

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem g8_ushift_slice_lip {e r₀ : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (a b : Fin N),
      GoodEvent 2 e r₀ δ H M Zf t (src.filter (fun k => k ≠ a ∧ k ≠ b)) Z →
      (∀ y : Phase d,
        ‖Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z a y) a b t‖ ≤ C) ∧
      ∀ x v v' : Pos d,
        ‖Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z a (x, v')) a b t -
          Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z a (x, v)) a b t‖ ≤
        C * (N : ℝ) ^ (-(δ / 4)) * ‖v' - v‖ := by
  obtain ⟨CU, hCU, hU⟩ := Ushift_norm_le hd hs hK2 hKb hr hχ hαs hr₀ hw hsol hZ
  obtain ⟨CD, hCD, hDs⟩ := Ushift_blk_sum hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  refine ⟨max CU (CD + 1), lt_max_of_lt_left hCU, fun κ K₀ δ H M N hκ hR t ht src Z a b hG => ?_⟩
  obtain ⟨hN2, -, hH, -, -, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < (N : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hN0 _
  have hnot : a ∉ src.filter (fun k => k ≠ a ∧ k ≠ b) := by simp
  have hset : (src.filter (fun k => k ≠ a ∧ k ≠ b)).filter (fun k => k ≠ a ∧ k ≠ b) =
      src.filter (fun k => k ≠ a ∧ k ≠ b) := by
    ext k; simp only [Finset.mem_filter]; tauto
  have hUeq : ∀ Y : Config d N,
      Ushift K χ r₀ M δ H (alpha d e) f Zf (src.filter (fun k => k ≠ a ∧ k ≠ b)) Y a b t =
      Ushift K χ r₀ M δ H (alpha d e) f Zf src Y a b t := fun Y => by
    unfold Ushift Bfield
    rw [hset]
  have hGu : ∀ y : Phase d,
      GoodEvent 2 e r₀ δ H M Zf t (src.filter (fun k => k ≠ a ∧ k ≠ b)) (Function.update Z a y) :=
    fun y => (goodEvent_update_of_notMem hnot Z y).2 hG
  refine ⟨fun y => ?_, fun x v v' => ?_⟩
  · rw [← hUeq]
    exact (hU κ K₀ δ H M N hκ hR t ht _ 2 le_rfl _ (hGu y) a b).trans (le_max_left _ _)
  · set L : ℝ := (CD + 1) * (N : ℝ) ^ (-(δ / 4)) with hL
    set G : Pos d → Pos d := fun v =>
      Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z a (x, v)) a b t with hGdef
    have hcalm : ∀ v₀ : Pos d, ∀ᶠ v in nhds v₀, ‖G v - G v₀‖ ≤ L * ‖v - v₀‖ := fun v₀ => by
      obtain ⟨D, hD, hsum⟩ := hDs κ K₀ δ H M N hκ hR t ht _ 2 le_rfl
        (Function.update Z a (x, v₀)) (hGu (x, v₀)) a b
      have hD' : HasFDerivAt (fun p : Phase d =>
          Ushift K χ r₀ M δ H (alpha d e) f Zf src
            (Function.update (Function.update Z a (x, v₀)) a p) a b t)
          (D a) (Function.update Z a (x, v₀) a) := by
        have := hD a
        simpa only [hUeq] using this
      have hcv := calmV_of_hasFDerivAt
        (F := fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y a b t) hD' hx0
      have hbound : ‖(D a).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤
          CD * (N : ℝ) ^ (-(δ / 4)) := by
        have h1 : blkN H (D a) ≤ ∑ k, blkN H (D k) :=
          Finset.single_le_sum (f := fun k => blkN H (D k))
            (fun k _ => blkN_nonneg hH.le _) (Finset.mem_univ a)
        have h2 : ‖(D a).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤ blkN H (D a) := by
          unfold blkN
          nlinarith [mul_nonneg hH.le (norm_nonneg ((D a).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))))]
        linarith
      have hZa : Function.update Z a (x, v₀) a = (x, v₀) := Function.update_self _ _ _
      unfold CalmV at hcv
      rw [hZa] at hcv
      refine hcv.mono fun v hv => ?_
      have e1 : updV (Function.update Z a (x, v₀)) a v = Function.update Z a (x, v) := by
        unfold updV
        rw [hZa, Function.update_idem]
      simp only [e1] at hv
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : L = CD * (N : ℝ) ^ (-(δ / 4)) + (N : ℝ) ^ (-(δ / 4)) := by rw [hL]; ring
      linarith
    have key := norm_sub_le_of_calm (F := G) hcalm v v'
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le)
      (norm_nonneg _)

end KineticRiesz.Impl.LaneAG
