module

public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.Packet.Scale
public import KineticRiesz.Impl.LaneH.Packet.Conformal
public import KineticRiesz.Impl.LaneH.Packet.FreeFlow
public import KineticRiesz.Impl.LaneN.Packet.Section0c

/-! # The law of the conformal position at finite physical time

In the initial coordinates of lines 7319–7323 the second variable is v − x.
First undo this shear. Then use the transport identity and measure preservation
from P25 before integrating out the velocity and dilating space. This yields
an identity of real set integrals, directly comparable to density_formula.
-/

set_option autoImplicit false
public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory KineticRiesz
open scoped ContDiff

variable {d : ℕ}

@[expose] noncomputable def packetShear : Phase d ≃ₜ Phase d where
  toFun p := (p.1, p.1 + p.2)
  invFun z := (z.1, z.2 - z.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem packetShear_apply (p : Phase d) : packetShear p = (p.1, p.1 + p.2) := rfl

/-- Position in conformal variables indexed by original time. -/
@[expose] noncomputable def packetY (Φ : ℝ → Phase d → Phase d) (t : ℝ) (p : Phase d) : Pos d :=
  (1 + t)⁻¹ • (Φ t (packetShear p)).1

theorem setIntegral_dilated_density {A : ℝ} (hA : 0 < A) (q : Phase d → ℝ)
    (hq : Integrable q) (S : Set (Pos d)) (hS : MeasurableSet S) :
    ∫ p in (fun p : Phase d => A⁻¹ • p.1) ⁻¹' S, q p =
      ∫ y in S, spatialDensity (scaleDatum A⁻¹ q) y := by
  let U := (fun x : Pos d => A⁻¹ • x) ⁻¹' S
  have hU : MeasurableSet U := (measurable_const_smul A⁻¹) hS
  let V := (Prod.fst : Phase d → Pos d) ⁻¹' U
  have hV : MeasurableSet V := measurable_fst hU
  have hq' : Integrable q ((volume : Measure (Pos d)).prod volume) := hq
  have hs : ∀ x, ∫ v, V.indicator q (x, v) = U.indicator (spatialDensity q) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact integral_congr_ae (ae_of_all _ fun v => indicator_of_mem (show (x, v) ∈ V from hx) q)
    · rw [indicator_of_notMem hx]
      have hz : (∫ _ : Pos d, (0 : ℝ)) = 0 := integral_zero _ _
      refine Eq.trans ?_ hz
      exact integral_congr_ae (ae_of_all _ fun v => indicator_of_notMem (show (x, v) ∉ V from hx) q)
  have hi : S.indicator (spatialDensity (scaleDatum A⁻¹ q)) =
      fun y => A ^ d * U.indicator (spatialDensity q) (A • y) := by
    funext y
    have he : A • y ∈ U ↔ y ∈ S := by simp [U, inv_smul_smul₀ hA.ne']
    by_cases hy : y ∈ S
    · simp [indicator_of_mem hy, indicator_of_mem (he.mpr hy), spatialDensity_scaleDatum, inv_pow]
    · simp [indicator_of_notMem hy, indicator_of_notMem (he.not.mpr hy)]
  change ∫ p in V, q p = _
  rw [← integral_indicator hV, Measure.volume_eq_prod, integral_prod _ (hq'.indicator hV),
    ← integral_indicator hS, hi, integral_const_mul,
    Measure.integral_comp_smul volume (U.indicator (spatialDensity q)) A,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hA d)),
    ← mul_assoc, mul_inv_cancel₀ (pow_pos hA d).ne', one_mul]
  exact integral_congr_ae (ae_of_all _ hs)

theorem conformal_density_law {s κ T t : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hT : 0 < T) {g : Phase d → ℝ} (hg : IsProbDensity g)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (ht : t ∈ Icc 0 T) (S : Set (Pos d)) (hS : MeasurableSet S) :
    ∫ p in (packetY Φ t) ⁻¹' S, g (packetShear p) =
      ∫ y in S, spatialDensity (scaleDatum ((1+t)⁻¹) (f t)) y := by
  have hshear : MeasurePreserving (packetShear (d := d)) volume volume :=
    measurePreserving_prod_add volume volume
  obtain ⟨hc, hi, hmp⟩ := flow_mp hs hT hf hΦ t ht
  have he : MeasurableEmbedding (Φ t) := hc.measurableEmbedding hi
  have htrans : f t ∘ Φ t = g := funext
    (RemStab.perturbed_comp_flow ⟨le_rfl,hT.le⟩ (RemStab.perturbed_of_smooth hf) hΦ t ht)
  have hft : Integrable (f t) := (hmp.integrable_comp_emb he).mp (by rw [htrans]; exact hg.2.1)
  let V := (fun p : Phase d => (1 + t)⁻¹ • p.1) ⁻¹' S
  change ∫ p in packetShear ⁻¹' (Φ t ⁻¹' V), g (packetShear p) = _
  rw [hshear.setIntegral_preimage_emb packetShear.measurableEmbedding g (Φ t ⁻¹' V),
    ← htrans]
  exact (hmp.setIntegral_preimage_emb he (f t) V).trans
    (setIntegral_dilated_density (add_pos_of_pos_of_nonneg one_pos ht.1) _ hft S hS)

#print axioms setIntegral_dilated_density
#print axioms conformal_density_law

end KineticRiesz.Impl.LaneH.Packet
