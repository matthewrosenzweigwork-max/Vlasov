module

public import KineticRiesz.Impl.LaneH.Packet.Sym
public import KineticRiesz.Frozen.Shared.densMeas

/-! # Lane H checked helper: lem:packet P24e (laws of the scattering velocities)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P24 (source l.7603-7606, eq:anis first two assertions).
* `phaseIso O₁ O₂`, `measurePreserving_phaseIso`: `(x, v) ↦ (O₁ x, O₂ v)` preserves Lebesgue measure on phase space.
* `measurePreserving_densMeas`: an isometry fixing `g` and Lebesgue measure preserves `densMeas g`.
* `densMeas_compl_tsupport`: `densMeas g` is carried by `tsupport g`.
* `lim_rev_rel`, `lim_diagO_rel`: uniform velocity limits inherit the flow symmetries of `Sym.lean`.
* `map_eq_of_rel`: `law U₋ = law (S U₊)`; `integral_eq_zero_of_odd`: `∫ U = 0` for `U` odd under a preserving map.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.LaneA.LocalUniq (vflip vflip_apply)

variable {d : ℕ}

/-- The phase isometry `(x, v) ↦ (O₁ x, O₂ v)`. -/
@[expose] noncomputable def phaseIso (O₁ O₂ : Pos d ≃ₗᵢ[ℝ] Pos d) : Phase d ≃ₗᵢ[ℝ] Phase d where
  toLinearEquiv := O₁.toLinearEquiv.prodCongr O₂.toLinearEquiv
  norm_map' := fun z => by simp [Prod.norm_def]

theorem phaseIso_apply (O₁ O₂ : Pos d ≃ₗᵢ[ℝ] Pos d) (z : Phase d) :
    phaseIso O₁ O₂ z = (O₁ z.1, O₂ z.2) := rfl

theorem measurePreserving_phaseIso (O₁ O₂ : Pos d ≃ₗᵢ[ℝ] Pos d) :
    MeasurePreserving (phaseIso O₁ O₂) volume volume :=
  (O₁.measurePreserving).prod (O₂.measurePreserving)

theorem measurePreserving_densMeas (σ : Phase d ≃ₗᵢ[ℝ] Phase d) (hσ : MeasurePreserving σ volume volume)
    {g : Phase d → ℝ} (hg : ∀ z, g (σ z) = g z) :
    MeasurePreserving σ (densMeas g) (densMeas g) := by
  refine ⟨σ.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply σ.continuous.measurable hA, densMeas,
    withDensity_apply _ (σ.continuous.measurable hA), withDensity_apply _ hA,
    ← hσ.setLIntegral_comp_preimage_emb σ.toHomeomorph.measurableEmbedding
      (fun z => ENNReal.ofReal (g z)) A]
  simp only [hg]

theorem densMeas_compl_tsupport (g : Phase d → ℝ) : densMeas g (tsupport g)ᶜ = 0 := by
  rw [densMeas, withDensity_apply _ (isClosed_tsupport g).isOpen_compl.measurableSet]
  rw [setLIntegral_congr_fun (isClosed_tsupport g).isOpen_compl.measurableSet
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz] : ∀ z ∈ (tsupport g)ᶜ,
      ENNReal.ofReal (g z) = ENNReal.ofReal 0)]
  simp

theorem lim_rev_rel {Φ : ℝ → Phase d → Phase d} {K : Set (Phase d)} {Up Um : Phase d → Pos d}
    (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hflow : ∀ t z, Φ (-t) (diagO O (vflip z)) = diagO O (vflip (Φ t z)))
    (hP : TendstoUniformlyOn (fun t z => (Φ t z).2) Up atTop K)
    (hM : TendstoUniformlyOn (fun t z => (Φ t z).2) Um atBot K)
    {z : Phase d} (hz : z ∈ K) (hσz : diagO O (vflip z) ∈ K) :
    Um (diagO O (vflip z)) = -O (Up z) := by
  have h1 := (hM.tendsto_at hσz).comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun t => -O ((Φ t z).2)) atTop (𝓝 (-O (Up z))) :=
    ((O.continuous.tendsto _).comp (hP.tendsto_at hz)).neg
  refine tendsto_nhds_unique (h1.congr fun t => ?_) h2
  show (Φ (-t) (diagO O (vflip z))).2 = _
  rw [hflow]
  simp only [diagO_apply, vflip_apply, map_neg]

theorem lim_diagO_rel {Φ : ℝ → Phase d → Phase d} {K : Set (Phase d)} {U : Phase d → Pos d}
    {l : Filter ℝ} [l.NeBot] (O : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hflow : ∀ t z, Φ t (diagO O z) = diagO O (Φ t z))
    (hU : TendstoUniformlyOn (fun t z => (Φ t z).2) U l K)
    {z : Phase d} (hz : z ∈ K) (hσz : diagO O z ∈ K) :
    U (diagO O z) = O (U z) := by
  have h1 := hU.tendsto_at hσz
  have h2 : Tendsto (fun t => O ((Φ t z).2)) l (𝓝 (O (U z))) :=
    (O.continuous.tendsto _).comp (hU.tendsto_at hz)
  refine tendsto_nhds_unique (h1.congr fun t => ?_) h2
  show (Φ t (diagO O z)).2 = _
  rw [hflow]
  rfl

theorem map_eq_of_rel {μ : Measure (Phase d)} {σ τ : Phase d → Phase d}
    (hσ : MeasurePreserving σ μ μ) (hτ : MeasurePreserving τ μ μ) {K : Set (Phase d)} (hK : μ Kᶜ = 0)
    {Up Um : Phase d → Pos d} (S : Pos d ≃ₗᵢ[ℝ] Pos d)
    (hrel : ∀ z ∈ K, Um (σ z) = -S (Up z)) (hodd : ∀ z ∈ K, Up (τ z) = -Up z)
    (hUp : AEMeasurable Up μ) (hUm : AEMeasurable Um μ) :
    μ.map Um = μ.map (fun z => S (Up z)) := by
  have hK' : ∀ᵐ z ∂μ, z ∈ K := ae_iff.2 hK
  have hSU : AEMeasurable (fun z => S (Up z)) μ := S.continuous.measurable.comp_aemeasurable hUp
  calc μ.map Um = (μ.map σ).map Um := by rw [hσ.map_eq]
    _ = μ.map (Um ∘ σ) :=
      AEMeasurable.map_map_of_aemeasurable (by rw [hσ.map_eq]; exact hUm) hσ.measurable.aemeasurable
    _ = μ.map (fun z => -S (Up z)) := Measure.map_congr (hK'.mono fun z hz => hrel z hz)
    _ = μ.map ((fun z => S (Up z)) ∘ τ) :=
      Measure.map_congr (hK'.mono fun z hz => by simp [hodd z hz])
    _ = (μ.map τ).map (fun z => S (Up z)) :=
      (AEMeasurable.map_map_of_aemeasurable (by rw [hτ.map_eq]; exact hSU)
        hτ.measurable.aemeasurable).symm
    _ = μ.map (fun z => S (Up z)) := by rw [hτ.map_eq]

theorem integral_eq_zero_of_odd {μ : Measure (Phase d)} (τ : Phase d ≃ₗᵢ[ℝ] Phase d)
    (hτ : MeasurePreserving τ μ μ) {K : Set (Phase d)} (hK : μ Kᶜ = 0) {U : Phase d → Pos d}
    (hodd : ∀ z ∈ K, U (τ z) = -U z) : ∫ z, U z ∂μ = 0 := by
  have hK' : ∀ᵐ z ∂μ, z ∈ K := ae_iff.2 hK
  have h1 : ∫ z, U (τ z) ∂μ = ∫ z, U z ∂μ := hτ.integral_comp τ.toHomeomorph.measurableEmbedding U
  have h2 : ∫ z, U (τ z) ∂μ = -∫ z, U z ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (hK'.mono fun z hz => hodd z hz)
  have h3 := h1.symm.trans h2
  have h4 : (2 : ℝ) • ∫ z, U z ∂μ = 0 := by
    calc (2 : ℝ) • ∫ z, U z ∂μ = (∫ z, U z ∂μ) + ∫ z, U z ∂μ := two_smul _ _
      _ = (∫ z, U z ∂μ) + -∫ z, U z ∂μ := by rw [← h3]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h4).resolve_left two_ne_zero

end KineticRiesz.Impl.LaneH.Packet
