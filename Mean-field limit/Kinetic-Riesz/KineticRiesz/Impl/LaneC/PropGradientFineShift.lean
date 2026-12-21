module

public import KineticRiesz.Impl.LaneC.ShiftsED

/-!
# prop:gradient G7a (author E, reviewer C): weighted calm bounds for the position shift `E_i^{ij}(u)`

Source l.2606-2617 (`|E| + |∂E| ≤ C ∫_u^t (w-u)(1 + h⁻¹(N-1)⁻¹ Σ_k g(z_i(w), z_k(w))) dw`), in the a.e./calm form of PRD-69
(review C, condition C3): the target `z_i = Z_{t,u}(y)` is parametrised by its state `y` at time `u`; `|E|` and the local upper
Lipschitz constant in `y` are bounded by `C W(y)` before any supremum (`fine_shift_calm`), and, on the good event for every
target value, `W ≤ 6 N^{-δ/4}` and `y ↦ E` is globally `C N^{-δ/4}`-Lipschitz (`fine_shift_lip`, condition C2: calm everywhere
⇒ Lipschitz, `norm_sub_le_of_calm`). Built from the staged S4 internals (`Bpt_le`, `integral_clm_calm`, `maj_int_le`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal Interval

section Calm

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

omit [NormedSpace ℝ V] in
/-- A map that is upper-Lipschitz with constant `L` at every point is continuous. -/
theorem continuous_of_calm {F : V → W} {L : ℝ}
    (hF : ∀ x, ∀ᶠ y in 𝓝 x, ‖F y - F x‖ ≤ L * ‖y - x‖) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hF x)
  refine continuousAt_of_locally_lipschitz hr L fun y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact hball hy

/-- **Calm everywhere ⇒ globally Lipschitz** (on a normed space, via the segment and the Dini-type
bound `image_le_of_liminf_slope_right_le_deriv_boundary`). -/
theorem norm_sub_le_of_calm {F : V → W} {L : ℝ}
    (hF : ∀ x, ∀ᶠ y in 𝓝 x, ‖F y - F x‖ ≤ L * ‖y - x‖) (a b : V) :
    ‖F b - F a‖ ≤ L * ‖b - a‖ := by
  have hFc := continuous_of_calm hF
  set g : ℝ → V := fun s => a + s • (b - a) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  set f : ℝ → ℝ := fun s => ‖F (g s) - F a‖ with hf
  have hfc : Continuous f := ((hFc.comp hgc).sub continuous_const).norm
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := f) (a := 0) (b := 1)
    hfc.continuousOn (B := fun s => L * ‖b - a‖ * s) (B' := fun _ => L * ‖b - a‖)
    (by simp [hf, hg]) (by fun_prop)
    (fun x _ => ((hasDerivAt_id x).const_mul (L * ‖b - a‖)).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x _ r hr => by
      have hev : ∀ᶠ z in 𝓝[>] x, slope f x z ≤ L * ‖b - a‖ := by
        have h1 : ∀ᶠ z in 𝓝 x, ‖F (g z) - F (g x)‖ ≤ L * ‖g z - g x‖ :=
          hgc.continuousAt.eventually (hF (g x))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hxz
        have hxz' : 0 < z - x := sub_pos.2 hxz
        have hgz : g z - g x = (z - x) • (b - a) := by simp only [hg, sub_smul]; abel
        rw [slope_def_field, div_le_iff₀ hxz']
        have : f z - f x ≤ ‖F (g z) - F (g x)‖ := by
          simp only [hf]
          calc ‖F (g z) - F a‖ - ‖F (g x) - F a‖ ≤ ‖(F (g z) - F a) - (F (g x) - F a)‖ :=
                norm_sub_norm_le _ _
            _ = ‖F (g z) - F (g x)‖ := by congr 1; abel
        rw [hgz, norm_smul, Real.norm_of_nonneg hxz'.le] at hz
        nlinarith
      exact (hev.mono fun z hz => hz.trans_lt hr).frequently)
  have h1 := key (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa [hf, hg] using h1

end Calm

variable {d : ℕ}

theorem norm_le_inl_add_inr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Phase d →L[ℝ] V) :
    ‖A‖ ≤ ‖A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
      ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ := by
  refine A.opNorm_le_bound (by positivity) fun p => ?_
  have e : A p = A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) p.1 +
      A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) p.2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    congr 1; ext <;> simp
  rw [e]
  calc _ ≤ ‖A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) p.1‖ +
        ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) p.2‖ := norm_add_le _ _
    _ ≤ ‖A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ * ‖p.1‖ +
        ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * ‖p.2‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖A.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ * ‖p‖ +
        ‖A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * ‖p‖ := by
        gcongr
        · exact norm_fst_le p
        · exact norm_snd_le p
    _ = _ := by ring

/-- Scalar weights of the target-label calm constant: `(w-u)² L² |B| + (w-u) L (|∂ₓB| + |∂ᵥB|)`
against `h|B| + h|∂ₓB| + |∂ᵥB| ≤ G`, keeping the factor `(w-u)/h`. -/
theorem ineq_W {Cq L h b X V G δw : ℝ} (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hδ0 : 0 ≤ δw) (hδh : δw ≤ h) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hG : h * b + (h * X + V) ≤ G) :
    Cq * δw ^ 2 * (L * L) * b + Cq * δw * (L * (X + V)) ≤
      Cq * (L * L + 2 * L) * (δw * h⁻¹ * G) := by
  set q := δw * h⁻¹ with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hδ : δw = q * h := by rw [hqdef, mul_assoc, inv_mul_cancel₀ hh0.ne', mul_one]
  have hq1 : q ≤ 1 := by
    rw [hqdef]; calc δw * h⁻¹ ≤ h * h⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hh0.ne'
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0.le hX]
  have hXG : h * X ≤ G := by nlinarith [mul_nonneg hh0.le hb]
  have hVG : V ≤ G := by nlinarith [mul_nonneg hh0.le hb, mul_nonneg hh0.le hX]
  rw [hδ]
  have t1 : q * h * (h * b) ≤ q * (h * b) := by
    have : q * h ≤ q := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have t1' : (q * h) ^ 2 * b ≤ q * G := by
    have e : (q * h) ^ 2 * b = q * (q * h * (h * b)) := by ring
    rw [e]
    have : q * h * (h * b) ≤ G := by nlinarith [mul_le_mul_of_nonneg_left hbG hq0]
    exact mul_le_mul_of_nonneg_left this hq0
  have t2 : q * h * X ≤ q * G := by
    have e : q * h * X = q * (h * X) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hXG hq0
  have t3 : q * h * V ≤ q * G := by
    have : q * h * V ≤ q * V := by
      have : q * h ≤ q := by nlinarith
      exact mul_le_mul_of_nonneg_right this hV
    exact this.trans (mul_le_mul_of_nonneg_left hVG hq0)
  have e1 : Cq * (q * h) ^ 2 * (L * L) * b = Cq * (L * L) * ((q * h) ^ 2 * b) := by ring
  have e2 : Cq * (q * h) * (L * (X + V)) = Cq * L * (q * h * X + q * h * V) := by ring
  have e3 : Cq * (L * L + 2 * L) * (q * G) = Cq * (L * L) * (q * G) + Cq * L * (q * G + q * G) := by ring
  rw [e1, e2, e3]
  have hCL : 0 ≤ Cq * L := mul_nonneg hCq hL
  have hCLL : 0 ≤ Cq * (L * L) := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left t1' hCLL)
    (mul_le_mul_of_nonneg_left (add_le_add t2 t3) hCL)

theorem ineq_W0 {Cq h b X V G δw : ℝ} (hCq : 0 ≤ Cq)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hδ0 : 0 ≤ δw) (hh0 : 0 < h)
    (hG : h * b + (h * X + V) ≤ G) :
    Cq * δw * b ≤ Cq * (δw * h⁻¹ * G) := by
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0.le hX]
  have e : Cq * δw * b = Cq * (δw * h⁻¹ * (h * b)) := by
    field_simp
  rw [e]
  have : δw * h⁻¹ * (h * b) ≤ δw * h⁻¹ * G := mul_le_mul_of_nonneg_left hbG (by positivity)
  exact mul_le_mul_of_nonneg_left this hCq

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- The target weight of G7a: `W = ∫_u^t (w-u) h⁻¹ (N-1)⁻¹ Σ_{m∈src} (g(z_i(w), z_m(w)) + h) dw`. -/
def fineW (δ h α M r₀ : ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t u : ℝ)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i : Fin N) : ℝ :=
  ∫ w' in u..t, (w' - u) * h⁻¹ * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
    (gMaj N δ h α M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) + h))

/-- **G7a.** For the target `z_i = Z_{t,u}(y)` (state at time `u`), `|E_i^{ij}(u)|` and the local
(upper) Lipschitz constant of `y ↦ E_i^{ij}(u)` in the full phase variable `y` are `≤ C W`. -/
theorem fine_shift_calm (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (i j : Fin N),
      ∀ u ∈ Icc (max (t - h) 0) t, ∀ y₀ : Phase d,
      ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y₀)) i j t u‖ ≤
          C * fineW δ h (alpha d e) M r₀ Zf t u src (Function.update Z i (flowAt Zf t u y₀)) i ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 y₀,
        ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y)) i j t u -
          Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y₀)) i j t u‖ ≤
        (C * fineW δ h (alpha d e) M r₀ Zf t u src (Function.update Z i (flowAt Zf t u y₀)) i + ε) *
          ‖y - y₀‖ := by
  obtain ⟨CB, hCB, hpt⟩ := Bpt_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hDf, hfc, hJc, ⟨L0, hL0⟩⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  set L := max L0 0 with hLdef
  have hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ L := fun a b z =>
    (hL0 a b z).trans (le_max_left _ _)
  have hLn : 0 ≤ L := le_max_right _ _
  set C0 := Cq * (L * L + 2 * L + 1) * (2 * CB) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0 + 1, by positivity, fun κ K₀ δ h M N hκ hR t ht src Z i j u hu y₀ => ?_⟩
  obtain ⟨hN2, hM, hh, -, hh1, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have htu : t - u ≤ h := by linarith [hu.1, le_max_left (t - h) 0]
  have hsub : uIcc u t ⊆ Icc 0 (T : ℝ) := uIcc_subset_Icc huT ht
  set Φt : Phase d → Phase d := flowAt Zf t u with hΦt
  set Z' : Config d N := Function.update Z i (Φt y₀) with hZ'
  have hZ'i : Z' i = Φt y₀ := Function.update_self _ _ _
  have hupd : ∀ y, Function.update Z i (Φt y) = Function.update Z' i (Φt y) := fun y => by
    rw [hZ', Function.update_idem]
  set α := alpha d e with hα
  set Gw : ℝ → ℝ := fun w' => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
    (gMaj N δ h α M r₀ (flowAt Zf w' t (Z' i)) (flowAt Zf w' t (Z' m)) + h) with hGw
  set G' : ℝ → ℝ := fun w' => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * CB *
    gMaj N δ h α M r₀ (flowAt Zf w' t (Z' i)) (flowAt Zf w' t (Z' m)) + CB * h) with hG'
  have hNi : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hG'le : ∀ w', G' w' ≤ 2 * CB * Gw w' := fun w' => by
    simp only [hG', hGw]
    calc ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * CB *
          gMaj N δ h α M r₀ (flowAt Zf w' t (Z' i)) (flowAt Zf w' t (Z' m)) + CB * h)
        ≤ ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 2 * CB *
          (gMaj N δ h α M r₀ (flowAt Zf w' t (Z' i)) (flowAt Zf w' t (Z' m)) + h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by nlinarith [hh.le, hCB.le]) hNi
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hgc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hGwc : Continuous Gw := by
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
    exact (continuous_gMaj_comp hM (hgc (Z' i)) (hgc (Z' m))).add continuous_const
  have hWc : Continuous fun w' => (w' - u) * h⁻¹ * Gw w' := by fun_prop
  have hGw0 : ∀ w', 0 ≤ Gw w' := fun w' =>
    mul_nonneg hNi (Finset.sum_nonneg fun m _ => add_nonneg (gMaj_nonneg hN0 hh.le hM _ _) hh.le)
  have hW0 : 0 ≤ fineW δ h α M r₀ Zf t u src Z' i :=
    intervalIntegral.integral_nonneg hut fun w' hw' =>
      mul_nonneg (mul_nonneg (by linarith [hw'.1]) (inv_nonneg.2 hh.le)) (hGw0 w')
  have hWeq : fineW δ h α M r₀ Zf t u src Z' i = ∫ w' in u..t, (w' - u) * h⁻¹ * Gw w' := rfl
  -- per-time bound at Z' (target label only)
  have hBpt : ∀ w' ∈ Icc u t,
      h * ‖Bfield K χ r₀ M δ h α f Zf src Z' i j t w'‖ +
        (h * ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h α f Zf src
          (Function.update Z' i p) i j t w') (Z' i)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
        ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h α f Zf src
          (Function.update Z' i p) i j t w') (Z' i)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖) ≤
        G' w' := fun w' hw' => by
    have hw'T : w' ∈ Icc (0 : ℝ) T := ⟨hu0.trans hw'.1, hw'.2.trans ht.2⟩
    have hwt : |w' - t| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2]
    have hb := hpt κ K₀ δ h M N hκ hR t ht w' hw'T hwt src Z' i j
    refine le_trans ?_ hb
    refine add_le_add le_rfl ?_
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ blkN h (fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ h α f Zf src (Function.update Z' k p) i j t w') (Z' k)) := fun k _ => by
      simp only [blkN]; positivity
    exact Finset.single_le_sum hnn (Finset.mem_univ i)
  -- the E formula
  have eF : ∀ Y : Config d N, Eshift K χ r₀ M δ h α f Zf src Y i j t u =
      -∫ w' in u..t, LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Y i))
        (Bfield K χ r₀ M δ h α f Zf src Y i j t w') := fun Y =>
    LemFieldderAux.Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ h α src Y i j t u
  have hwT : ∀ w' ∈ uIcc u t, w' ∈ Icc (0 : ℝ) T := fun w' hw' => hsub hw'
  have hAEb : ∀ w' ∈ uIcc u t, ∀ z, ‖LemFieldderAux.velJacAt Zf u w' z‖ ≤ Cq * |u - w'| :=
    fun w' hw' z => velJacAt_norm_le z (hq u huT w' (hwT w' hw') z z).1
  constructor
  · -- |E| ≤ C W
    rw [eF, norm_neg]
    have hmaj : ∀ w' ∈ Ioc u t, ‖LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z' i))
        (Bfield K χ r₀ M δ h α f Zf src Z' i j t w')‖ ≤ C0 * ((w' - u) * h⁻¹ * Gw w') := by
      intro w' hw'
      have hw'c : w' ∈ Icc u t := ⟨hw'.1.le, hw'.2⟩
      have hw'u : w' ∈ uIcc u t := Icc_subset_uIcc hw'c
      have habs : |u - w'| = w' - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hw'.1])]
      have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hAEb w' hw'u (flowAt Zf w' t (Z' i))) (norm_nonneg
          (Bfield K χ r₀ M δ h α f Zf src Z' i j t w')))
      rw [habs] at h1
      have h2 := ineq_W0 hCq (norm_nonneg _) (norm_nonneg _) (by linarith [hw'.1] : (0 : ℝ) ≤ w' - u)
        hh (hBpt w' hw'c)
      have h3 : Cq * ((w' - u) * h⁻¹ * G' w') ≤ Cq * ((w' - u) * h⁻¹ * (2 * CB * Gw w')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG'le w')
          (mul_nonneg (by linarith [hw'.1]) (inv_nonneg.2 hh.le))) hCq
      have hq0 : 0 ≤ (w' - u) * h⁻¹ * Gw w' :=
        mul_nonneg (mul_nonneg (by linarith [hw'.1]) (inv_nonneg.2 hh.le)) (hGw0 w')
      have h4 : Cq * ((w' - u) * h⁻¹ * (2 * CB * Gw w')) ≤ C0 * ((w' - u) * h⁻¹ * Gw w') := by
        have e : Cq * ((w' - u) * h⁻¹ * (2 * CB * Gw w')) = (Cq * 1 * (2 * CB)) * ((w' - u) * h⁻¹ * Gw w') := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hq0
        rw [hC0]
        have : Cq * 1 ≤ Cq * (L * L + 2 * L + 1) := mul_le_mul_of_nonneg_left (by nlinarith) hCq
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    calc ‖∫ w' in u..t, LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z' i))
          (Bfield K χ r₀ M δ h α f Zf src Z' i j t w')‖
        ≤ ∫ w' in u..t, C0 * ((w' - u) * h⁻¹ * Gw w') :=
          intervalIntegral.norm_integral_le_of_norm_le hut (ae_of_all _ fun w' hw' => hmaj w' hw')
            ((hWc.const_mul C0).intervalIntegrable _ _)
      _ = C0 * fineW δ h α M r₀ Zf t u src Z' i := by
          rw [intervalIntegral.integral_const_mul, hWeq]
      _ ≤ C0 * fineW δ h α M r₀ Zf t u src Z' i + fineW δ h α M r₀ Zf t u src Z' i :=
          le_add_of_nonneg_right hW0
      _ = (C0 + 1) * fineW δ h α M r₀ Zf t u src Z' i := by ring
  · intro ε hε
    have hAc := (LemFieldderAux.velJacAt_props hd hK2 hs hKb hr hw hsol hZ u).1
    have hAEl : ∀ w' ∈ uIcc u t, ∀ z z', ‖LemFieldderAux.velJacAt Zf u w' z -
        LemFieldderAux.velJacAt Zf u w' z'‖ ≤ Cq * (u - w') ^ 2 * ‖z - z'‖ := fun w' hw' z z' => by
      have := (hq u huT w' (hwT w' hw') z z').2.1
      rw [LemFieldderAux.blkL_apply, LemFieldderAux.blkL_apply] at this
      exact this
    have hcont1 : ContinuousOn (fun w' : ℝ => Cq * |u - w'|) (uIcc u t) := by fun_prop
    have hcont2 : ContinuousOn (fun w' : ℝ => Cq * (u - w') ^ 2) (uIcc u t) := by fun_prop
    have hnn2 : ∀ w' ∈ uIcc u t, 0 ≤ Cq * (u - w') ^ 2 := fun _ _ => by positivity
    have hΦC : ContDiff ℝ 1 Φt := contDiff_one_iff_fderiv.2 ⟨fun z => (hDf t u z).differentiableAt,
      hJc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
    have hΦp : LemFieldderAux.IsParamC1On (Icc 0 (T : ℝ)) (fun (_ : ℝ) (y : Phase d) => Φt y) :=
      LemFieldderAux.IsParamC1On.of_contDiff hΦC
    have hzp := (LemFieldderAux.flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t).comp
      ((upd_param (Icc 0 (T : ℝ)) Z' i i).comp hΦp)
    have hbp := LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ h α src
      (fun _ y => Function.update Z' i (Φt y)) (fun m => (upd_param _ Z' i m).comp hΦp) i j t
    obtain ⟨h1, h2⟩ := integral_clm_calm (La := fun w' => Cq * |u - w'|)
      (Λ := fun w' => Cq * (u - w') ^ 2) hut hsub hAc hcont1 hcont2 hnn2 hAEb hAEl hzp hbp y₀
    have e0 : Function.update Z' i (Φt y₀) = Z' := by rw [← hZ'i, Function.update_eq_self]
    simp only [e0] at h1 h2
    have hmain : ∫ w' in u..t, (Cq * (u - w') ^ 2 *
        ‖fderiv ℝ (fun y => flowAt Zf w' t (Function.update Z' i (Φt y) i)) y₀‖ *
        ‖Bfield K χ r₀ M δ h α f Zf src Z' i j t w'‖ + Cq * |u - w'| *
        ‖fderiv ℝ (fun y => Bfield K χ r₀ M δ h α f Zf src (Function.update Z' i (Φt y)) i j t w') y₀‖) ≤
        C0 * fineW δ h α M r₀ Zf t u src Z' i := by
      rw [hWeq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hut h1 ((hWc.const_mul C0).intervalIntegrable _ _)
        fun w' hw' => ?_
      have hw'u : w' ∈ uIcc u t := Icc_subset_uIcc hw'
      have hw'T := hwT w' hw'u
      have hδ0 : (0 : ℝ) ≤ w' - u := by linarith [hw'.1]
      have hδh : w' - u ≤ h := by linarith [hw'.2]
      have habs : |u - w'| = w' - u := by rw [abs_sub_comm, abs_of_nonneg hδ0]
      have hsq : (u - w') ^ 2 = (w' - u) ^ 2 := by ring
      have hDz : ‖fderiv ℝ (fun y => flowAt Zf w' t (Function.update Z' i (Φt y) i)) y₀‖ ≤ L * L := by
        have ez : (fun y => flowAt Zf w' t (Function.update Z' i (Φt y) i)) = flowAt Zf w' t ∘ Φt :=
          funext fun y => by simp
        rw [ez, ((hDf w' t (Φt y₀)).comp y₀ (hDf t u y₀)).fderiv]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hL _ _ _) (hL _ _ _) (norm_nonneg _) hLn)
      set D := fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h α f Zf src
        (Function.update Z' i p) i j t w') (Z' i) with hD
      have hΨ : DifferentiableAt ℝ (fun p : Phase d => Bfield K χ r₀ M δ h α f Zf src
          (Function.update Z' i p) i j t w') (Φt y₀) :=
        (LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ h α src
          (fun _ (p : Phase d) => Function.update Z' i p) (fun m => upd_param _ Z' i m) i j t).2.1
          w' hw'T (Φt y₀)
      have hDb : ‖fderiv ℝ (fun y => Bfield K χ r₀ M δ h α f Zf src
          (Function.update Z' i (Φt y)) i j t w') y₀‖ ≤
          L * (‖D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
            ‖D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖) := by
        have hc : HasFDerivAt (fun y => Bfield K χ r₀ M δ h α f Zf src
            (Function.update Z' i (Φt y)) i j t w') (D.comp (fderiv ℝ Φt y₀)) y₀ := by
          have := hΨ.hasFDerivAt.comp y₀ (hDf t u y₀)
          rw [hD, hZ'i]
          exact this
        rw [hc.fderiv]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul (hL _ _ _) (norm_le_inl_add_inr D) (norm_nonneg _) hLn
      have hW := ineq_W hCq hLn (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ0 hδh hh hh1
        (hBpt w' hw')
      have hq0 : 0 ≤ (w' - u) * h⁻¹ * Gw w' :=
        mul_nonneg (mul_nonneg hδ0 (inv_nonneg.2 hh.le)) (hGw0 w')
      have h3 : Cq * (L * L + 2 * L) * ((w' - u) * h⁻¹ * G' w') ≤ C0 * ((w' - u) * h⁻¹ * Gw w') := by
        have h3a : (w' - u) * h⁻¹ * G' w' ≤ 2 * CB * ((w' - u) * h⁻¹ * Gw w') := by
          have := mul_le_mul_of_nonneg_left (hG'le w') (mul_nonneg hδ0 (inv_nonneg.2 hh.le))
          linarith
        have h3b : 0 ≤ Cq * (L * L + 2 * L) := by positivity
        calc Cq * (L * L + 2 * L) * ((w' - u) * h⁻¹ * G' w')
            ≤ Cq * (L * L + 2 * L) * (2 * CB * ((w' - u) * h⁻¹ * Gw w')) :=
              mul_le_mul_of_nonneg_left h3a h3b
          _ = (Cq * (L * L + 2 * L) * (2 * CB)) * ((w' - u) * h⁻¹ * Gw w') := by ring
          _ ≤ C0 * ((w' - u) * h⁻¹ * Gw w') := by
              refine mul_le_mul_of_nonneg_right ?_ hq0
              rw [hC0]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCq)
                (by positivity)
      rw [habs, hsq]
      have hb0 := norm_nonneg (Bfield K χ r₀ M δ h α f Zf src Z' i j t w')
      have hCδ : 0 ≤ Cq * (w' - u) := mul_nonneg hCq hδ0
      have hCδ2 : 0 ≤ Cq * (w' - u) ^ 2 := by positivity
      calc Cq * (w' - u) ^ 2 *
            ‖fderiv ℝ (fun y => flowAt Zf w' t (Function.update Z' i (Φt y) i)) y₀‖ *
            ‖Bfield K χ r₀ M δ h α f Zf src Z' i j t w'‖ + Cq * (w' - u) *
            ‖fderiv ℝ (fun y => Bfield K χ r₀ M δ h α f Zf src
              (Function.update Z' i (Φt y)) i j t w') y₀‖
          ≤ Cq * (w' - u) ^ 2 * (L * L) * ‖Bfield K χ r₀ M δ h α f Zf src Z' i j t w'‖ +
            Cq * (w' - u) * (L * (‖D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
              ‖D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖)) := by
            gcongr
        _ ≤ _ := hW.trans h3
    refine (h2 ε hε).mono fun y hy => ?_
    rw [hupd y, eF, eF, neg_sub_neg, norm_sub_rev]
    refine hy.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine le_trans (add_le_add_left (by exact hmain) ε) ?_
    have hW1 : C0 * fineW δ h α M r₀ Zf t u src Z' i ≤ (C0 + 1) * fineW δ h α M r₀ Zf t u src Z' i :=
      calc C0 * fineW δ h α M r₀ Zf t u src Z' i
          ≤ C0 * fineW δ h α M r₀ Zf t u src Z' i + fineW δ h α M r₀ Zf t u src Z' i :=
            le_add_of_nonneg_right hW0
        _ = (C0 + 1) * fineW δ h α M r₀ Zf t u src Z' i := by ring
    exact add_le_add hW1 le_rfl

/-- **G7a, uniform form.** On the good event for every target value, `W ≤ 6 N^{-δ/4}`, and
`y ↦ E_i^{ij}(u)` (target `z_i = Z_{t,u}(y)`) is globally `C N^{-δ/4}`-Lipschitz on the phase space. -/
theorem fine_shift_lip (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (i j : Fin N),
      ∀ u ∈ Icc (max (t - h) 0) t, ∀ a ≤ (2 : ℝ),
      (∀ y : Phase d, GoodEvent a e r₀ δ h M Zf t src (Function.update Z i (flowAt Zf t u y))) →
      (∀ y : Phase d, fineW δ h (alpha d e) M r₀ Zf t u src
          (Function.update Z i (flowAt Zf t u y)) i ≤ 6 * (N : ℝ) ^ (-(δ / 4))) ∧
      ∀ y y' : Phase d,
        ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y')) i j t u -
          Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y)) i j t u‖ ≤
        C * (N : ℝ) ^ (-(δ / 4)) * ‖y' - y‖ := by
  obtain ⟨C, hC, hcalm⟩ := fine_shift_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨6 * C + 1, by positivity, fun κ K₀ δ h M N hκ hR t ht src Z i j u hu a ha hG => ?_⟩
  obtain ⟨hN2, hM, hh, -, hh1, -, hh2, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < (N : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hN0 _
  have hNi : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hut : u ≤ t := hu.2
  have htu : t - u ≤ h := by linarith [hu.1, le_max_left (t - h) 0]
  have hgc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hWle : ∀ y : Phase d, fineW δ h (alpha d e) M r₀ Zf t u src
      (Function.update Z i (flowAt Zf t u y)) i ≤ 6 * (N : ℝ) ^ (-(δ / 4)) := fun y => by
    set Z' := Function.update Z i (flowAt Zf t u y) with hZ'
    have hmaj := maj_int_le src Z' i (C := 1 / 2) (by norm_num) hM hh.le hN2 ha hh2 hfc hu (hG y)
    have hc1 : ∀ m, Continuous fun r : ℝ =>
        gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) := fun m =>
      continuous_gMaj_comp hM (hgc (Z' i)) (hgc (Z' m))
    have hGc : Continuous fun r : ℝ => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * (1 / 2) *
        gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + 1 / 2 * h) :=
      continuous_const.mul (continuous_finsetSum _ fun m _ => by
        have := hc1 m; fun_prop)
    have hWc : Continuous fun r : ℝ => (r - u) * h⁻¹ * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
        (gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h)) := by
      have : Continuous fun r : ℝ => ∑ m ∈ src,
          (gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h) :=
        continuous_finsetSum _ fun m _ => (hc1 m).add continuous_const
      fun_prop
    calc fineW δ h (alpha d e) M r₀ Zf t u src Z' i
        ≤ ∫ r in u..t, 2 * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * (1 / 2) *
          gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + 1 / 2 * h)) := by
          refine intervalIntegral.integral_mono_on hut (hWc.intervalIntegrable _ _)
            ((hGc.const_mul 2).intervalIntegrable _ _) fun r hr => ?_
          have hq1 : (r - u) * h⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ hh]; linarith [hr.2]
          have hq0 : 0 ≤ (r - u) * h⁻¹ := mul_nonneg (by linarith [hr.1]) (inv_nonneg.2 hh.le)
          have hS0 : 0 ≤ ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
              (gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h) :=
            mul_nonneg hNi (Finset.sum_nonneg fun m _ =>
              add_nonneg (gMaj_nonneg hN0 hh.le hM _ _) hh.le)
          have e2 : 2 * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * (1 / 2) *
              gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + 1 / 2 * h)) =
              ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, (2 *
              gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [e2]
          calc (r - u) * h⁻¹ * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
                (gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h))
              ≤ 1 * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
                (gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h)) :=
                mul_le_mul_of_nonneg_right hq1 hS0
            _ ≤ ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, (2 *
                gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + h) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by
                  linarith [gMaj_nonneg (δ := δ) (α := alpha d e) (r₀ := r₀) hN0 hh.le hM
                    (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m))]) hNi
      _ = 2 * ∫ r in u..t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * (1 / 2) *
          gMaj N δ h (alpha d e) M r₀ (flowAt Zf r t (Z' i)) (flowAt Zf r t (Z' m)) + 1 / 2 * h) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * (1 * (4 * (1 / 2) + 2 * (1 / 2)) * (N : ℝ) ^ (-(δ / 4))) := by linarith
      _ = 6 * (N : ℝ) ^ (-(δ / 4)) := by ring
  refine ⟨hWle, fun y y' => ?_⟩
  have hcalmU : ∀ y₀ : Phase d, ∀ᶠ y in 𝓝 y₀,
      ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y)) i j t u -
        Eshift K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z i (flowAt Zf t u y₀)) i j t u‖ ≤
      ((6 * C + 1) * (N : ℝ) ^ (-(δ / 4))) * ‖y - y₀‖ := fun y₀ => by
    refine ((hcalm κ K₀ δ h M N hκ hR t ht src Z i j u hu y₀).2 _ hx0).mono fun y hy => ?_
    refine hy.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left (hWle y₀) hC.le
    linarith
  exact norm_sub_le_of_calm (F := fun y => Eshift K χ r₀ M δ h (alpha d e) f Zf src
    (Function.update Z i (flowAt Zf t u y)) i j t u) hcalmU y y'

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
