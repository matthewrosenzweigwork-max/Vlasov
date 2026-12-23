module

public import KineticRiesz.Impl.LaneD.L4Core
public import KineticRiesz.Impl.LaneA.LocalUniqRev

/-!
# lem:local, node L4 (L4Neg): negative times by velocity reflection (lane D)

Source: proof of lem:local, l.9820 ("negative times are symmetric"). Let `R (x, v) = (x, -v)` (A's `LocalUniq.vflip`,
reused from staging/KineticRiesz/Impl/LaneA/LocalUniqRev.lean). A member `(χ, κ, Φ, fe)` with data `g` gives the
member `(χ, κ, Φ', fe')` with data `g ∘ R`, where `Φ' t = R ∘ Φ (-t) ∘ R` and `fe' t = fe (-t) ∘ R`:
- `neg_flow`: `Φ'` is continuous and solves the regularised equation with data `g ∘ R`. This follows the computation
  in A's `kinFlow_measurePreserving` (LocalFlowLiouville), with `z' ↦ R z'` in the force;
- `neg_dens`: `fe'` transports `g ∘ R` along `Φ'`;
- data and bound transfer: `norm_iter_vflip`;
- `field_vflip`: the regularised field of `f ∘ R` equals that of `f` (via A's `rieszFieldSmooth_vflip`).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Neg

open KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneH.MollKernel

variable {d : ℕ}

theorem vflip_eq_fun : (⇑(vflip (d := d))) = KineticRiesz.LaneA.LocalFlow.vflip := funext fun _ => rfl

theorem vflip_mp' : MeasurePreserving (vflip (d := d)) volume volume := by
  rw [vflip_eq_fun]; exact KineticRiesz.LaneA.LocalFlow.vflip_mp

theorem integral_vflip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Phase d → E) :
    ∫ z, f (vflip z) = ∫ z, f z :=
  vflip_mp'.integral_comp (vflip (d := d)).toHomeomorph.measurableEmbedding f

theorem integrable_vflip {f : Phase d → ℝ} (hf : Integrable f) : Integrable (fun z => f (vflip z)) :=
  (vflip_mp'.integrable_comp_emb (vflip (d := d)).toHomeomorph.measurableEmbedding).2 hf

theorem norm_vflip (z : Phase d) : ‖vflip z‖ = ‖z‖ := (vflip (d := d)).norm_map z

theorem norm_iter_vflip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Phase d → F) (k : ℕ)
    (z : Phase d) : ‖iteratedFDeriv ℝ k (fun z => f (vflip z)) z‖ = ‖iteratedFDeriv ℝ k f (vflip z)‖ :=
  (vflip (d := d)).norm_iteratedFDeriv_comp_right f z k

/-- The reflected flow solves the regularised equation with reflected data. -/
theorem neg_flow {s κ : ℝ} {χ : Pos d → ℝ} {g : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ u z).2, κ • ∫ z', g z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) :
    Continuous (fun p : ℝ × Phase d => vflip (Φ (-p.1) (vflip p.2))) ∧
    ∀ t z, vflip (Φ (-t) (vflip z)) = z + ∫ u in (0 : ℝ)..t,
      ((vflip (Φ (-u) (vflip z))).2, κ • ∫ z', g (vflip z') •
        mollKernel s χ ((vflip (Φ (-u) (vflip z))).1 - (vflip (Φ (-u) (vflip z'))).1)) := by
  refine ⟨(vflip (d := d)).continuous.comp (hΦc.comp (continuous_fst.neg.prodMk
    ((vflip (d := d)).continuous.comp continuous_snd))), fun t z => ?_⟩
  set w := vflip z with hw
  set G : ℝ → Phase d := fun u =>
    ((Φ u w).2, κ • ∫ z', g z' • mollKernel s χ ((Φ u w).1 - (Φ u z').1)) with hG
  have hrefl : ∫ u in (0 : ℝ)..(-t), G u = -∫ r in (0 : ℝ)..t, G (-r) := by
    rw [intervalIntegral.integral_comp_neg (f := G), neg_zero, intervalIntegral.integral_symm]
  have e1 : vflip (Φ (-t) w) = z - vflip (∫ r in (0 : ℝ)..t, G (-r)) := by
    rw [hΦ (-t) w, ← hG, hrefl, map_add, map_neg, hw, vflip_vflip, sub_eq_add_neg]
  have e2 : vflip (∫ r in (0 : ℝ)..t, G (-r)) = ∫ r in (0 : ℝ)..t, vflip (G (-r)) :=
    ((vflip (d := d)).toLinearIsometry.intervalIntegral_comp_comm (fun r => G (-r))).symm
  rw [e1, e2, sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  have hI : ∫ z', g (vflip z') • mollKernel s χ ((Φ (-r) w).1 - (Φ (-r) (vflip z')).1) =
      ∫ z', g z' • mollKernel s χ ((Φ (-r) w).1 - (Φ (-r) z').1) :=
    integral_vflip (fun y => g y • mollKernel s χ ((Φ (-r) w).1 - (Φ (-r) y).1))
  simp only [hG, vflip_apply, Prod.neg_mk, neg_neg]
  rw [← hI]
  rfl

/-- The reflected density transports the reflected data. -/
theorem neg_dens {g : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {fe : ℝ → Phase d → ℝ}
    (hfe : ∀ t z, fe t (Φ t z) = g z) (t : ℝ) (z : Phase d) :
    fe (-t) (vflip (vflip (Φ (-t) (vflip z)))) = g (vflip z) := by
  rw [vflip_vflip]; exact hfe (-t) (vflip z)

theorem mollPhase_vflip (χ : Pos d → ℝ) (f : Phase d → ℝ) :
    mollPhase χ (fun z => f (vflip z)) = fun z => mollPhase χ f (vflip z) := by
  funext z; simp only [mollPhase, vflip_apply]

theorem field_vflip (s : ℝ) (χ : Pos d → ℝ) (f : Phase d → ℝ) :
    rieszFieldSmooth s (mollPhase χ (fun z => f (vflip z))) = rieszFieldSmooth s (mollPhase χ f) := by
  rw [mollPhase_vflip]; exact rieszFieldSmooth_vflip s (mollPhase χ f)

/-- Data properties transfer to `g ∘ R`. -/
theorem neg_data {s : ℝ} {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) (hgi : Integrable g)
    (hmom : s = 0 → Integrable (fun z : Phase d => g z * ‖z‖)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => g (vflip z)) ∧
    (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fun z => g (vflip z)) z‖ ≤ C) ∧
    Integrable (fun z => g (vflip z)) ∧
    (s = 0 → Integrable (fun z : Phase d => g (vflip z) * ‖z‖)) := by
  refine ⟨hg.comp (vflip (d := d)).contDiff, fun k L => ?_, integrable_vflip hgi, fun h0 => ?_⟩
  · obtain ⟨C, hC⟩ := hgd k L
    exact ⟨C, fun z => by rw [norm_iter_vflip, ← norm_vflip z]; exact hC _⟩
  · have := integrable_vflip (hmom h0)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [norm_vflip]

theorem neg_weighted {g : Phase d → ℝ} {n : ℕ} {A p : ℝ}
    (hgb : ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ A * (1 + ‖y‖) ^ p) :
    ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i (fun z => g (vflip z)) y‖ ≤ A * (1 + ‖y‖) ^ p :=
  fun i hi y => by rw [norm_iter_vflip, ← norm_vflip y]; exact hgb i hi _

end KineticRiesz.Impl.LaneD.L4Neg
