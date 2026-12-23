module

public import KineticRiesz.Impl.LaneD.JointCont
public import KineticRiesz.Impl.LaneD.ParamInt

/-! # lem:packet S-F4 (top_order_equation), part 3: time families and phase derivatives of the integral equation (lane SF)

Source: l.7356 (integrated form of eq:conformal) and l.7455-7490 (differentiate it `m` and `m+1` times in the phase variable).
* `JC_iter`: joint continuity is inherited by `x ↦ D^j (g x)`;
* `JC_projIcc`: a family smooth on `[0, u*]` with jointly continuous derivatives on `[0,u*] × univ`, extended in time by
  `projIcc`, is `JC` on `ℝ` (as needed by `ParamInt`);
* `iteratedFDeriv_integral_smul`: `D^n ∫ c(v) G_v = ∫ c(v) D^n G_v`;
* `iteratedFDeriv_affine_add_integral`: for `Y = ℓ + λ ∫ c(v) G_v` with `ℓ` linear, `D^k Y = λ ∫ c(v) D^k G_v` for `k ≥ 2`.
Reuse (staged, lane D): `JointCont.JC` and its closure lemmas, `ParamInt.iteratedFDeriv_integral_param`.
Proof-internal helpers; no frozen statement. -/

set_option autoImplicit false

public section

open Set
open scoped ContDiff

namespace KineticRiesz.Impl.LaneSF.Packet

open KineticRiesz.Impl.LaneD.JointCont

theorem JC_iter {X : Type*} [TopologicalSpace X] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → E → F} (hg : JC g) :
    ∀ j : ℕ, JC (fun x => iteratedFDeriv ℝ j (g x)) := by
  intro j
  induction j with
  | zero =>
    have e : (fun x => iteratedFDeriv ℝ 0 (g x)) =
        fun x => (continuousMultilinearCurryFin0 ℝ E F).symm ∘ g x := by
      funext x
      exact iteratedFDeriv_zero_eq_comp
    rw [e]
    exact JC.comp (JC.const (LinearIsometryEquiv.contDiff _)) hg
  | succ j ih =>
    have e : (fun x => iteratedFDeriv ℝ (j + 1) (g x)) =
        fun x => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm ∘
          fderiv ℝ (iteratedFDeriv ℝ j (g x)) := by
      funext x
      exact iteratedFDeriv_succ_eq_comp_left
    rw [e]
    exact JC.comp (JC.const (LinearIsometryEquiv.contDiff _)) ih.fderiv

theorem JC_projIcc {ustar : ℝ} (h : 0 ≤ ustar) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E → F}
    (hs : ∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (g u))
    (hc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (g q.1) q.2) (Icc 0 ustar ×ˢ univ)) :
    JC (fun u => g (projIcc 0 ustar h u)) := by
  refine ⟨fun u => hs _ (projIcc 0 ustar h u).2, fun j => ?_⟩
  have hm : Continuous (fun q : ℝ × E => (((projIcc 0 ustar h q.1 : Icc (0 : ℝ) ustar) : ℝ), q.2)) :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
  exact (hc j).comp_continuous hm (fun q => ⟨(projIcc 0 ustar h q.1).2, mem_univ _⟩)

theorem iteratedFDeriv_integral_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : ℝ → E → F} (hG : JC G)
    {c : ℝ → ℝ} (hc : Continuous c) (a b : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => ∫ v in a..b, c v • G v z) =
      fun z => ∫ v in a..b, c v • iteratedFDeriv ℝ n (G v) z := by
  have e : ∀ (v : ℝ) (j : ℕ) (z : E), iteratedFDeriv ℝ j (fun z => c v • G v z) z =
      c v • iteratedFDeriv ℝ j (G v) z := fun v j z =>
    iteratedFDeriv_const_smul_apply ((hG.1 v).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [KineticRiesz.Impl.LaneD.ParamInt.iteratedFDeriv_integral_param a b n
    (G := fun v z => c v • G v z) (fun v => (hG.1 v).const_smul (c v))
    (fun j => ((hc.comp continuous_fst).smul (hG.2 j)).congr fun q => (e q.1 j q.2).symm)]
  funext z
  simp only [e]

theorem iteratedFDeriv_clm_eq_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E →L[ℝ] F) {k : ℕ} (hk : 2 ≤ k) (x : E) :
    iteratedFDeriv ℝ k ℓ x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right]
  have e : (fun y => fderiv ℝ ℓ y) = fun _ => ℓ := funext fun y => ℓ.fderiv
  rw [e, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  exact LinearIsometryEquiv.map_zero _

theorem iteratedFDeriv_affine_add_integral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ℓ : E →L[ℝ] F) (lam a b : ℝ)
    {c : ℝ → ℝ} (hc : Continuous c) {G : ℝ → E → F} (hG : JC G) {Yu : E → F} (hY : ContDiff ℝ ∞ Yu)
    (hYeq : ∀ z, Yu z = ℓ z + lam • ∫ v in a..b, c v • G v z) {k : ℕ} (hk : 2 ≤ k) (z : E) :
    iteratedFDeriv ℝ k Yu z = lam • ∫ v in a..b, c v • iteratedFDeriv ℝ k (G v) z := by
  set I : E → F := fun z => ∫ v in a..b, c v • G v z with hIdef
  have hI := iteratedFDeriv_integral_smul hG hc a b k
  have e1 : Yu - ⇑ℓ = lam • I := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, hYeq y, hIdef]
    abel
  have hd : iteratedFDeriv ℝ k Yu z = iteratedFDeriv ℝ k (Yu - ⇑ℓ) z := by
    rw [iteratedFDeriv_sub_apply (hY.contDiffAt.of_le (by exact_mod_cast le_top))
      (ℓ.contDiff.contDiffAt), iteratedFDeriv_clm_eq_zero ℓ hk, sub_zero]
  rw [hd, e1]
  by_cases hl : lam = 0
  · subst hl
    simp
  · have hIs : ContDiff ℝ ∞ I := by
      have e2 : I = lam⁻¹ • (Yu - ⇑ℓ) := by rw [e1, smul_smul, inv_mul_cancel₀ hl, one_smul]
      rw [e2]
      exact (hY.sub ℓ.contDiff).const_smul _
    rw [iteratedFDeriv_const_smul_apply (hIs.contDiffAt.of_le (by exact_mod_cast le_top)), hI]

end KineticRiesz.Impl.LaneSF.Packet

end
