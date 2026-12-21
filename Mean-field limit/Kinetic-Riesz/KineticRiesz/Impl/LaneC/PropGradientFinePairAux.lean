module

public import KineticRiesz.Impl.LaneC.PropGradientTwohitParts
public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero

/-!
# prop:gradient G7f, F1-F3 (author E, reviewer C): the two endpoints of a pair term

Source l.2595-2612 (`#fine-mean`): with the exterior fixed, the two shifts of a pair term are functions of their own
endpoint only ("both shifts omit the other label"), and the endpoints are transported from time `t` to time `u`.
- F1 `Eshift_pair_left`, `Eshift_pair_right`: in `Z' = update (update Z i a) j b`, `E_i^{ij}(Z')` reads only `a` and
  `E_j^{ji}(Z')` reads only `b` (staged `Eshift_update_fixed`).
- F2 `flowAt_flowAt_cancel`: `Z_{u,t} ∘ Z_{t,u} = id` on `[0,T]` (staged `flowAt_inv_lip_drift`).
- F3 `map_flowAt_densAt`, `integral_densAt_flowAt`: `(Z_{t,u})_# (f_u dz) = f_t dz` (through `f_t dz = (Φ_t)_# (f₀ dz)` and
  `Z_{t,u} ∘ Φ_u = Φ_t`), so `∫ G df_t = ∫ G ∘ Z_{t,u} df_u` for every a.e.-strongly measurable `G`;
  `integral_densAt_eq`: `∫ G d(f_u dz) = ∫ f_u • G`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

section Endpoints

variable (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
  (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))

/-- **F1 (first endpoint).** `E_i^{ij}(update (update Z i a) j b) = E_i^{ij}(update Z i a)`. -/
theorem Eshift_pair_left (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (a b : Phase d) (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src (Function.update (Function.update Z i a) j b) i j t u =
      Eshift K χ r₀ M δ H α f Zf src (Function.update Z i a) i j t u :=
  Eshift_update_fixed K χ r₀ M δ H α f Zf src (Function.update Z i a) hij b t u

/-- **F1 (second endpoint).** `E_j^{ji}(update (update Z i a) j b) = E_j^{ji}(update Z j b)`. -/
theorem Eshift_pair_right (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (a b : Phase d) (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src (Function.update (Function.update Z i a) j b) j i t u =
      Eshift K χ r₀ M δ H α f Zf src (Function.update Z j b) j i t u := by
  rw [Function.update_comm hij]
  exact Eshift_update_fixed K χ r₀ M δ H α f Zf src (Function.update Z j b) (Ne.symm hij) a t u

end Endpoints

section Transport

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
  (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)

include hd hs hK2 hKb hr hw hsol hZ in
/-- **F2.** `Z_{u,t}(Z_{t,u}(y)) = y` for `t, u ∈ [0,T]`. -/
theorem flowAt_flowAt_cancel {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) (y : Phase d) :
    flowAt Zf u t (flowAt Zf t u y) = y :=
  (LemFieldderAux.flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ).1 t ht u hu y

include hd hs hK2 hKb hr hw hsol hZ in
/-- `Z_{a,b}` is continuous. -/
theorem flowAt_continuous (a b : ℝ) : Continuous (flowAt Zf a b) := by
  obtain ⟨-, hc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  exact hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

include hd hs hK2 hKb hr hw hsol hZ in
/-- **F3 (measure form).** `(Z_{t,u})_# (f_u dz) = f_t dz` for `t, u ∈ [0,T]`. -/
theorem map_flowAt_densAt {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) :
    (densAt f u).map (flowAt Zf t u) = densAt f t := by
  have hc := flowAt_continuous hd hs hK2 hKb hr hw hsol hZ (Zf := Zf) t u
  have hcomp : flowAt Zf t u ∘ Φ u = Φ t := funext fun z =>
    LemFieldderAux.flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ ht hu z
  unfold densAt
  rw [← hsol.pushforward u hu, Measure.map_map hc.measurable (hsol.flow_continuous u hu).measurable,
    hcomp, hsol.pushforward t ht]

include hd hs hK2 hKb hr hw hsol hZ in
/-- **F3 (integral form).** `∫ G d(f_t dz) = ∫ G ∘ Z_{t,u} d(f_u dz)`. -/
theorem integral_densAt_flowAt {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase d → E}
    (hG : AEStronglyMeasurable G (densAt f t)) :
    ∫ a, G a ∂densAt f t = ∫ y, G (flowAt Zf t u y) ∂densAt f u := by
  have hc := flowAt_continuous hd hs hK2 hKb hr hw hsol hZ (Zf := Zf) t u
  have hm := map_flowAt_densAt hd hs hK2 hKb hr hw hsol hZ (Zf := Zf) ht hu
  rw [← hm] at hG ⊢
  exact integral_map hc.measurable.aemeasurable hG

include hsol in
/-- `∫ G d(f_u dz) = ∫ f_u • G` for `u ∈ [0,T]`. -/
theorem integral_densAt_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Phase d → E) :
    ∫ y, G y ∂densAt f u = ∫ y, f u y • G y := by
  have hfc : Continuous (f u) := (hsol.regular u hu).1.continuous
  unfold densAt
  rw [integral_withDensity_eq_integral_toReal_smul hfc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext y
  rw [ENNReal.toReal_ofReal (hsol.nonneg u hu y)]

end Transport

end KineticRiesz.Impl.LaneC.PropGradientAux
