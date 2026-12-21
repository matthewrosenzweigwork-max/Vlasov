module
public import KineticRiesz.Pro.GlobalCoordinates
public import KineticRiesz.Impl.LaneD.LocalKappaFlow
public import KineticRiesz.Impl.LaneD.JointCont
public import KineticRiesz.Impl.LaneA.LocalUniqFlow
public import KineticRiesz.Impl.LaneZ.Packet.YSmallCk

/-! Joint continuity of every spatial jet for the actual trajectories and
fields in lines 7299–7323. Only time is clamped. We change the initial
velocity coordinate before taking phase derivatives. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.LocalKappa KineticRiesz.Impl.LaneD.JointCont

variable {s κ T U : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

@[expose] noncomputable def shearedY (Φ : ℝ → Phase d → Phase d) (u : ℝ) (p : Phase d) :=
  confY Φ (packetShear p) u

theorem joint_extension (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ∃ X : ℝ → Phase d → Phase d, IsJC X ∧ ∀ t ∈ Icc 0 T, Φ t = X t := by
  obtain ⟨hF, hb⟩ := extField_reg (Or.inl hs) hT hf
  have hH := kinF_bdd hF hb κ
  obtain ⟨_,hC⟩ := hH.exists_bounds
  obtain ⟨X,hX⟩ := exists_gflow hH.isJC hC
  obtain ⟨K,hK⟩ := kinF_lipschitz hF hb κ
  refine ⟨X,gflow_isJC hH.isJC hC hX, ?_⟩
  exact charFlow_unique le_rfl hT.le hF.continuous
    (fun t ht => extField_of_mem _ _ _ ht) hK hX hΦ

theorem jc_time_change {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ → E → F} (h : IsJC H)
    {a : ℝ → ℝ} (ha : Continuous a) : IsJC (fun u => H (a u)) :=
  ⟨fun u => h.1 (a u), fun j => (h.2 j).comp ((ha.comp continuous_fst).prodMk continuous_snd)⟩

theorem jc_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H B : ℝ → E → F} (h : IsJC H)
    (he : ∀ u ∈ Icc 0 U, B u = H u) :
    (∀ u ∈ Icc 0 U, ContDiff ℝ ∞ (B u)) ∧
    ∀ i : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ i (B z.1) z.2)
      (Icc 0 U ×ˢ univ) := by
  refine ⟨fun u hu => he u hu ▸ h.1 u, fun j => (h.2 j).continuousOn.congr ?_⟩
  intro z hz
  simp only [he z.1 hz.1]


theorem packet_regularity (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (hU : 0 < U) (h1 : U < 1) (hTU : confT U ≤ T) :
    (∀ u ∈ Icc 0 U, ContDiff ℝ ∞ (confE s f u)) ∧
    (∀ i : ℕ, ContinuousOn (fun z : ℝ × Pos d => iteratedFDeriv ℝ i (confE s f z.1) z.2)
      (Icc 0 U ×ˢ univ)) ∧
    (∀ u ∈ Icc 0 U, ContDiff ℝ ∞ (shearedY Φ u)) ∧
    (∀ i : ℕ, ContinuousOn (fun z : ℝ × Phase d => iteratedFDeriv ℝ i (shearedY Φ z.1) z.2)
      (Icc 0 U ×ˢ univ)) ∧
    (∀ p : Phase d, ContDiffOn ℝ 2 (fun u => shearedY Φ u p) (Icc 0 U) ∧
      shearedY Φ 0 p = p.1 ∧ derivWithin (fun u => shearedY Φ u p) (Icc 0 U) 0 = p.2 ∧
      ∀ u ∈ Icc 0 U, derivWithin (derivWithin (fun v => shearedY Φ v p) (Icc 0 U)) (Icc 0 U) u =
        κ • ((1-u)^(s-2) • confE s f u (shearedY Φ u p))) := by
  let c : ℝ → ℝ := fun u => projIcc 0 U hU.le u
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hi (u : ℝ) (hu : u ∈ Icc 0 U) : c u = u := by simp [c, projIcc_of_mem hU.le hu]
  have hp (u : ℝ) : 0 < 1 - c u := sub_pos.mpr ((projIcc 0 U hU.le u).2.2.trans_lt h1)
  have ha : Continuous (fun u => 1 - c u) := continuous_const.sub hc
  have ht : Continuous (fun u => confT (c u)) := hc.div ha (fun u => (hp u).ne')
  obtain ⟨X,hX,heX⟩ := joint_extension hs hT hf hΦ
  let S : Phase d →L[ℝ] Phase d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  have hY := isJC_smul_fun ha (isJC_clm_comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))
    (isJC_comp_clm S (jc_time_change hX ht)))
  obtain ⟨hy,hyc⟩ := jc_restrict (B := shearedY Φ) (U := U) hY (by
    intro u hu
    rw [hi u hu]
    funext p
    rw [shearedY, confY, heX _ (maps_confT h1 hTU hu)]
    rfl)
  have hx := isJC_smul_fun (ha.inv₀ (fun u => (hp u).ne')) (isJC_const (contDiff_id (E := Pos d)))
  have hF := jc_time_change (extField_reg (Or.inl hs) hT hf).1 ht
  have hE := isJC_smul_fun ((ha.rpow_const (p := s + 1) (fun u => Or.inl (hp u).ne')).inv₀
    (fun u => (Real.rpow_pos_of_pos (hp u) _).ne')) (JC.comp (g := fun u => extField s hT.le f (confT (c u)))
      (f := fun u x => (1 - c u)⁻¹ • x) hF hx)
  obtain ⟨he,hec⟩ := jc_restrict (B := confE s f) (U := U) hE (by
    intro u hu
    rw [hi u hu]
    funext y
    simp only [Pi.inv_apply, hi u hu, confE, Function.comp_apply, extField_of_mem _ _ _ (maps_confT h1 hTU hu)]
    exact field_dilation_identity (Or.inl hs) hf (maps_confT h1 hTU hu)
      (sub_pos.mpr (hu.2.trans_lt h1)) y)
  refine ⟨he,hec,hy,hyc,fun p => ?_⟩
  obtain ⟨h₂, h₀, hd, -, hdd⟩ := conformal_ode (Or.inl hs) hT hf hΦ hU h1 hTU (packetShear p)
  refine ⟨h₂,h₀,?_,hdd⟩
  change derivWithin (confY Φ (packetShear p)) (Icc 0 U) 0 = _
  rw [hd, packetShear_apply]
  simp

#print axioms packet_regularity
end KineticRiesz.Impl.LaneH.Packet
