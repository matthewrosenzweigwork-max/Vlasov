module

public import KineticRiesz.Impl.LaneC.FailIII.ShearVol
public import KineticRiesz.Frozen.LaneG.GrpConfig

/-!
# th:failure (iii), node Fiii2: section maps are a translation plus shears plus a small Lipschitz error

Source l.6324-6337: "keep the `k` selected internal phases and member indices fixed and vary the `k`
center and boost variables only ... In variables `(C/h, P)` it is a translation followed, up to an
error of Lipschitz constant `o(1)`, by the shear `(c, p) ↦ (c ± p, p)`, by Lemma lem:perturb. More
precisely, let `F` be this map in the scaled variables `z`, and `L` the product of the `k` shears."

Deterministic and generic in the endpoint map `X` (the exact flow at time `t`, as a function of the
centres and boosts with the internal orbits `w` fixed). The selected groups are `e : Fin k → Fin n`
(injective), the selected members `a : Fin k → Fin m`; the unselected groups keep `(C₀, P₀)`.

* `secC`, `secP` (the section: `C (e l) = h • c_l`, `P (e l) = p_l`), `secMap` (the scaled endpoint
  `(x/h, v)` of the selected members), `secT` (translation), `secErr` (the error);
* `secMap_eq`: `secMap = secT + shearK (t/h) + secErr` (exact algebra);
* `lipschitzOnWith_secErr`: the lem:perturb Lipschitz clause (in the sup norm of
  `max (|ΔC|/h, |ΔP|)` over all groups) gives `Lip(secErr) ≤ η` on the allowed section.

Consumers: Fiii3 (`map_restrict_shear_le`, ShearVol) and Fiii5. Author C, reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open scoped ENNReal NNReal

variable {d m n k : ℕ}

/-- Centres on the section: `h • c_l` at the selected group `e l`, `C₀` elsewhere. -/
@[expose] def secC (e : Fin k → Fin n) (h : ℝ) (C₀ : Fin n → Pos d) (z : Fin k → Pos d × Pos d) :
    Fin n → Pos d :=
  Function.extend e (fun l => h • (z l).1) C₀

/-- Boosts on the section: `p_l` at the selected group `e l`, `P₀` elsewhere. -/
@[expose] def secP (e : Fin k → Fin n) (P₀ : Fin n → Pos d) (z : Fin k → Pos d × Pos d) :
    Fin n → Pos d :=
  Function.extend e (fun l => (z l).2) P₀

/-- The particle label of member `a l` of the selected group `e l`. -/
@[expose] def secIdx (e : Fin k → Fin n) (a : Fin k → Fin m) (l : Fin k) : Fin (m * n) :=
  finProdFinEquiv (a l, e l)

/-- The scaled endpoint `(x/h, v)` of the selected members. -/
@[expose] def secMap (e : Fin k → Fin n) (a : Fin k → Fin m) (h : ℝ)
    (X : (Fin n → Pos d) → (Fin n → Pos d) → Config d (m * n)) (C₀ P₀ : Fin n → Pos d)
    (z : Fin k → Pos d × Pos d) : Fin k → Pos d × Pos d :=
  fun l => (h⁻¹ • (X (secC e h C₀ z) (secP e P₀ z) (secIdx e a l)).1,
    (X (secC e h C₀ z) (secP e P₀ z) (secIdx e a l)).2)

/-- The translation: the scaled relative phase of the selected members at time `t`. -/
@[expose] def secT (e : Fin k → Fin n) (a : Fin k → Fin m) (h t : ℝ) (w : Fin n → ℝ → Config d m) :
    Fin k → Pos d × Pos d :=
  fun l => (h⁻¹ • (w (e l) t (a l)).1, (w (e l) t (a l)).2)

/-- The error: scaled difference of the endpoint and the isolated motion at time `t`. -/
@[expose] def secErr (e : Fin k → Fin n) (a : Fin k → Fin m) (h t : ℝ) (w : Fin n → ℝ → Config d m)
    (X : (Fin n → Pos d) → (Fin n → Pos d) → Config d (m * n)) (C₀ P₀ : Fin n → Pos d)
    (z : Fin k → Pos d × Pos d) : Fin k → Pos d × Pos d :=
  fun l => (h⁻¹ • ((X (secC e h C₀ z) (secP e P₀ z) (secIdx e a l)).1 -
      (grpConfig (secC e h C₀ z) (secP e P₀ z) w t (secIdx e a l)).1),
    (X (secC e h C₀ z) (secP e P₀ z) (secIdx e a l)).2 -
      (grpConfig (secC e h C₀ z) (secP e P₀ z) w t (secIdx e a l)).2)

theorem secC_apply_e {e : Fin k → Fin n} (he : Function.Injective e) (h : ℝ) (C₀ : Fin n → Pos d)
    (z : Fin k → Pos d × Pos d) (l : Fin k) : secC e h C₀ z (e l) = h • (z l).1 := by
  unfold secC
  exact he.extend_apply _ _ l

theorem secP_apply_e {e : Fin k → Fin n} (he : Function.Injective e) (P₀ : Fin n → Pos d)
    (z : Fin k → Pos d × Pos d) (l : Fin k) : secP e P₀ z (e l) = (z l).2 := by
  unfold secP
  exact he.extend_apply _ _ l

theorem secC_apply_of_notMem {e : Fin k → Fin n} {i : Fin n} (hi : ¬ ∃ l, e l = i) (h : ℝ)
    (C₀ : Fin n → Pos d) (z : Fin k → Pos d × Pos d) : secC e h C₀ z i = C₀ i := by
  unfold secC
  exact Function.extend_apply' _ _ _ hi

theorem secP_apply_of_notMem {e : Fin k → Fin n} {i : Fin n} (hi : ¬ ∃ l, e l = i)
    (P₀ : Fin n → Pos d) (z : Fin k → Pos d × Pos d) : secP e P₀ z i = P₀ i := by
  unfold secP
  exact Function.extend_apply' _ _ _ hi

theorem grpConfig_secIdx {e : Fin k → Fin n} (he : Function.Injective e) (a : Fin k → Fin m)
    (h t : ℝ) (w : Fin n → ℝ → Config d m) (C₀ P₀ : Fin n → Pos d) (z : Fin k → Pos d × Pos d)
    (l : Fin k) :
    grpConfig (secC e h C₀ z) (secP e P₀ z) w t (secIdx e a l) =
      (h • (z l).1 + t • (z l).2 + (w (e l) t (a l)).1, (z l).2 + (w (e l) t (a l)).2) := by
  simp only [grpConfig, secIdx, Equiv.symm_apply_apply, secC_apply_e he, secP_apply_e he]

/-- Fiii2 (algebra): the section map is the translation `secT`, plus the product of the shears
`(c, p) ↦ (c + (t/h) p, p)`, plus the error `secErr`. -/
theorem secMap_eq {e : Fin k → Fin n} (he : Function.Injective e) (a : Fin k → Fin m) {h : ℝ}
    (hh : h ≠ 0) (t : ℝ) (w : Fin n → ℝ → Config d m)
    (X : (Fin n → Pos d) → (Fin n → Pos d) → Config d (m * n)) (C₀ P₀ : Fin n → Pos d)
    (z : Fin k → Pos d × Pos d) :
    secMap e a h X C₀ P₀ z =
      secT e a h t w + shearK (fun _ => t / h) z + secErr e a h t w X C₀ P₀ z := by
  funext l
  simp only [secMap, secT, secErr, shearK, Pi.add_apply, grpConfig_secIdx he, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_
  · simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rw [show h⁻¹ * t = t / h by ring]
    abel
  · simp only
    abel

/-- The sup over all groups of the scaled centre/boost differences on the section is at most the sup
norm of the difference of the section variables. -/
theorem iSup_sec_le {e : Fin k → Fin n} (he : Function.Injective e) {h : ℝ} (hh : 0 < h)
    (C₀ P₀ : Fin n → Pos d) (z z' : Fin k → Pos d × Pos d) :
    (⨆ i, max (‖secC e h C₀ z i - secC e h C₀ z' i‖ / h) ‖secP e P₀ z i - secP e P₀ z' i‖) ≤
      ‖z - z'‖ := by
  refine Real.iSup_le (fun i => ?_) (norm_nonneg _)
  by_cases hi : ∃ l, e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [secC_apply_e he, secC_apply_e he, secP_apply_e he, secP_apply_e he, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']
    have h1 : ‖(z l).1 - (z' l).1‖ ≤ ‖z - z'‖ := by
      have := norm_fst_le ((z - z') l)
      exact this.trans (norm_le_pi_norm (z - z') l)
    have h2 : ‖(z l).2 - (z' l).2‖ ≤ ‖z - z'‖ := by
      have := norm_snd_le ((z - z') l)
      exact this.trans (norm_le_pi_norm (z - z') l)
    exact max_le h1 h2
  · rw [secC_apply_of_notMem hi, secC_apply_of_notMem hi, secP_apply_of_notMem hi,
      secP_apply_of_notMem hi, sub_self, sub_self, norm_zero, zero_div, max_self]
    exact norm_nonneg _

/-- Fiii2 (Lipschitz error): if the endpoint map `X` satisfies the Lipschitz clause of lem:perturb on
the allowed set `Al` with constant `η`, the error `secErr` is `η`-Lipschitz on the allowed section. -/
theorem lipschitzOnWith_secErr {e : Fin k → Fin n} (he : Function.Injective e) (a : Fin k → Fin m)
    {h t η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (w : Fin n → ℝ → Config d m)
    (Al : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (X : (Fin n → Pos d) → (Fin n → Pos d) → Config d (m * n))
    (hX : ∀ C P C' P', Al C P → Al C' P' → ∀ j,
      max (‖((X C P j).1 - (grpConfig C P w t j).1) - ((X C' P' j).1 - (grpConfig C' P' w t j).1)‖ / h)
        ‖((X C P j).2 - (grpConfig C P w t j).2) - ((X C' P' j).2 - (grpConfig C' P' w t j).2)‖ ≤
      η * ⨆ i, max (‖C i - C' i‖ / h) ‖P i - P' i‖)
    (C₀ P₀ : Fin n → Pos d) :
    LipschitzOnWith (Real.toNNReal η) (secErr e a h t w X C₀ P₀)
      {z | Al (secC e h C₀ z) (secP e P₀ z)} := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hη]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have hb := hX _ _ _ _ hz hz' (secIdx e a l)
  have hsup := iSup_sec_le he hh C₀ P₀ z z'
  simp only [secErr, Pi.sub_apply, Prod.mk_sub_mk, Prod.norm_def, ← smul_sub, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hh]
  rw [inv_mul_eq_div]
  exact hb.trans (mul_le_mul_of_nonneg_left hsup hη)

end KineticRiesz.Impl.LaneC.FailIII
