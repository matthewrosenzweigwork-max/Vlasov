module
public import KineticRiesz.Pro.BootSupport
public import KineticRiesz.Pro.PacketJets
public import KineticRiesz.Pro.TopP12

/-! # Uniform inputs for the averaged top-order terms
The two different sets of coordinates are kept explicit. The solution bounds
are for all intermediate times, and the inverse map is taken only at the
terminal time. -/
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.RemStab KineticRiesz.Impl.LaneH.G4b
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ} {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

open KineticRiesz.Impl.LaneO.Packet KineticRiesz.Pro.Top
variable {δ M R U K : ℝ} {m : ℕ} {Φ : ℝ → Phase d → Phase d}

theorem inverse_slice {Y W : Phase d → Pos d} {G : Phase d → ℝ}
    (h : Low m K Y W G) (y : Pos d) :
    ContDiff ℝ ∞ (fun ξ => (ξ,W (ξ,y))) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ : Pos d,
        ‖iteratedFDeriv ℝ i (fun q => (q,W (q,y))) ξ‖ ≤ 1 + K := by
  refine ⟨contDiff_id.prodMk (h.inv.comp (contDiff_id.prodMk contDiff_const)),?_⟩
  intro i hi hi' ξ
  let L := ContinuousLinearMap.inl ℝ (Pos d) (Pos d)
  let J := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let V := fun q => W (q,y)
  have norm_inl_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [L,Prod.norm_def]
  have norm_inr_le : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [J,Prod.norm_def]
  have he : (fun q => (q,W (q,y))) = fun q => L q + (J ∘ V) q := by
    funext q
    simp [L,J,V]
  have hc : ContDiffAt ℝ (i : WithTop ℕ∞) V ξ :=
    (h.ws y).contDiffAt.of_le (by exact_mod_cast hi')
  rw [he]
  refine (norm_iteratedFDeriv_clm_add_le L hi (J.contDiff.contDiffAt.comp ξ hc)).trans
    (add_le_add norm_inl_le ?_)
  exact (J.norm_iteratedFDeriv_comp_left hc le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_inr_le).trans (h.w2 y i hi hi' ξ))

theorem affine_perturbation {Y : Phase d → Pos d} {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (h : CkBOn (m-1) 1 (fun p : Phase d => Y p - p.1 - u • p.2)) :
    ∀ (p : Phase d) (i : ℕ), 1 ≤ i → i ≤ m - 1 → ‖iteratedFDeriv ℝ i Y p‖ ≤ 3 := by
  intro p i hi hi'
  let L := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + u • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  have hL : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    show ‖q.1 + u • q.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
    exact (add_le_add (norm_fst_le q)
      ((mul_le_of_le_one_left (norm_nonneg _) hu'.le).trans (norm_snd_le q))).trans
        (by rw [two_mul])
  have hr := norm_iteratedFDeriv_clm_add_le L hi
    (h.1.contDiffAt.of_le (by exact_mod_cast hi')) (x := p)
  have he : (fun z : Phase d => L z + (Y z - z.1 - u • z.2)) = Y := by
    funext z
    simp [L,← sub_add_eq_sub_sub]
  rw [he] at hr
  exact hr.trans ((add_le_add hL (h.2 i hi' p)).trans (by norm_num))

#print axioms inverse_slice
#print axioms affine_perturbation

theorem intermediate_datum (hf : IsSmoothRieszSol s κ f₀ 0 T f)
    (hU : U < 1) (hUT : confT U ≤ T)
    (hb : ∀ r ∈ Icc 0 (confT U), CkB m (M*(1+r)^δ) (confDensity f r))
    (hc : ∀ r ∈ Icc 0 (confT U), tsupport (confDensity f r) ⊆ closedBall 0 R)
    (u : ℝ) (hu : u ∈ Icc 0 U) :
    ∃ q : Phase d → ℝ, ContDiff ℝ ∞ q ∧
      (∀ i L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ i q z‖ ≤ C) ∧
      CkB m (M*(1-u)^(-δ)) (spatialDensity q) ∧
      tsupport (spatialDensity q) ⊆ closedBall 0 R ∧
      confE s f u = rieszFieldSmooth s q := by
  have ht := maps_confT hU hUT hu
  have hu1 := hu.2.trans_lt hU
  have hA : 0 < 1-u := sub_pos.2 hu1
  have hsm := contDiff_slice ht hf.smooth
  let q := scaleDatum (1-u) (f (confT u))
  have he : confDensity f (confT u) = spatialDensity q := by
    rw [confDensity,one_add_confT hu1,inv_inv]
  have ht' := maps_confT hU le_rfl hu
  have hρ := hb _ ht'
  have hR := hc _ ht'
  rw [he, one_add_confT hu1, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at hρ
  rw [he] at hR
  refine ⟨q,contDiff_scaleDatum _ hsm,?_,hρ,hR,rfl⟩
  intro i L
  obtain ⟨C,hC⟩ := hf.decay i L
  exact ⟨_,fun z => decay_scaleDatum hA hsm (hC _ ht) z i le_rfl⟩

#print axioms intermediate_datum
end KineticRiesz.Pro.Packet
