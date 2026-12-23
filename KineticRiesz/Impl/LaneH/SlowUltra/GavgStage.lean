module

public import KineticRiesz.Frozen.LaneH.LemGavgLiteralV3
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointFamily
public import KineticRiesz.Impl.LaneH.SlowUltra.MixBudget
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetCompact
public import KineticRiesz.Impl.LaneH.SlowUltra.RadialSeed
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

abbrev PacketParams (d L : ℕ) := Fin L → Pos d × Pos d

/-- All compact stage estimates concern a single original parameter law,
one family of smooth solutions, and products of that same family. -/
structure CompactStage (hd : 2 ≤ d) (s : ℝ) (f G₀ : Phase d → ℝ) (k : ℕ) (ε : ℝ) where
  L : ℕ
  ℓ : ℝ
  h : ℝ
  hpos : 0 < h
  hsmall : h < ε
  π : Measure (PacketParams d L)
  hπ : IsProbabilityMeasure π
  sol : PacketParams d L → ℝ → Phase d → ℝ
  hsol : ∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero G₀ ℓ ϖ) (-h) h (sol ϖ)
  hsolM : Measurable (fun q : PacketParams d L × Icc (-h) h × Phase d => sol q.1 q.2.1 q.2.2)
  K : Set (Phase d)
  hK : IsCompact K
  hKp : K ⊆ {z | 0 < f z}
  hKs : ∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧ tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K
  C : ℝ
  hC : ∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤ C * f z ∧ sol ϖ h (swapPhase hd z) ≤ C * f z
  hmean : ∀ z, (∫⁻ ϖ, ENNReal.ofReal (gBr hd sol h ϖ z)
    ∂(π.prod (ProbabilityTheory.uniformOn (univ : Set Bool)))) ≤ ENNReal.ofReal ((1+ε) * f z)
  hblock : klDiv (mixtureProduct (π.prod (ProbabilityTheory.uniformOn (univ : Set Bool)))
    (gBr hd sol h) k) (prodLaw f k) ≤ ENNReal.ofReal ε
  hEf : VlasovEnergyFinite s f
  hEg : ∀ᵐ ϖ ∂(π.prod (ProbabilityTheory.uniformOn (univ : Set Bool))), VlasovEnergyFinite s (gBr hd sol h ϖ)
  hEM : Measurable (fun ϖ => vlasovEnergy s (gBr hd sol h ϖ))
  hL : 1 ≤ L
  hℓ : 0 < ℓ
  hE : ∫⁻ ϖ, ‖vlasovEnergy s (gBr hd sol h ϖ) - vlasovEnergy s f‖ₑ
    ∂(π.prod (ProbabilityTheory.uniformOn (univ : Set Bool))) ≤ ENNReal.ofReal ε

/-- Choose one exact stage from the literal averaging theorem:
arbitrary small physical half-window, finite fixed-stage envelope, and the
block, energy, and one-particle errors on the **same** endpoint laws. -/
theorem compact_stage_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ (G₀ : Phase d → ℝ) (U : Phase d → Pos d) (M : ℝ),
      ContDiff ℝ ∞ G₀ ∧ HasCompactSupport G₀ ∧ IsProbDensity G₀ ∧
      Integrable U (densMeas G₀) ∧
      (∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) ∧
      Integrable (fun z => (U z ⟨0,by omega⟩)^2) (densMeas G₀) ∧
      Integrable (fun z => (U z ⟨1,by omega⟩)^2) (densMeas G₀) ∧
      (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
        Nonempty (CompactStage hd s (fCirc (compactRadial d) (compactRadial d) G₀ U) G₀ k ε) := by
  obtain ⟨G,Φ,Up,U,hG,hGc,hGp,-,-,⟨M,hM⟩,-,hU,-,hUi,-,-,hU0,hU1,hUne,hAll⟩ :=
    lem_gavg_literal_v3 d hd s hs hsd
  refine ⟨G 0,U,M,hG,hGc,hGp,hUi,norm_Uminus_le hM hU,hU0,hU1,hUne,?_⟩
  intro k ε hε
  let c := compactRadial d
  let D : ℝ := (1/(d:ℝ) + 1/s)/2
  have hD₀ : 1/(d:ℝ) < 1/s := one_div_lt_one_div_of_lt hs hsd
  have hD : 1/(d:ℝ) < D ∧ D < 1/s := ⟨by dsimp [D]; linarith,by dsimp [D]; linarith⟩
  obtain ⟨hcp,hcr,hcs,hcp0,hcp1⟩ := compactRadial_properties (d := d)
  have hcc : ∀ p ∈ ({c,c} : Set (Pos d → ℝ)), IsProbDens p ∧
      (∀ x y, ‖x‖ = ‖y‖ → p x = p y) ∧
      (false = false → ContDiff ℝ ∞ p ∧ (∀ x, ‖x‖ < 1 → 0 < p x) ∧ ∀ x, 1 ≤ ‖x‖ → p x = 0) ∧
      (false = true → ∃ κ : ℝ, ∀ x, p x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))) := by
    intro p hp
    have he : p = c := by simpa only [insert_eq_of_mem (mem_singleton c),mem_singleton_iff] using hp
    subst p
    exact ⟨hcp,hcr,fun _ => ⟨hcs,hcp0,hcp1⟩,fun he => Bool.noConfusion he⟩
  obtain ⟨C₀,-,hup,hlo⟩ := hAll false c c hcc D hD
  obtain ⟨η₀,hη₀,hlo⟩ := hlo k ε hε
  let η : ℝ := min η₀ 1 / 2
  have hη : 0 < η := half_pos (lt_min hη₀ one_pos)
  have hη₁ : η < 1 := by dsimp [η]; linarith [min_le_right η₀ (1:ℝ)]
  have hη₂ : η < η₀ := by dsimp [η]; linarith [min_le_left η₀ (1:ℝ)]
  obtain ⟨K,hK,hKp,A₁,hA₁,hup⟩ := hup η hη hη₁
  obtain ⟨A₂,hA₂,hlo⟩ := hlo η hη hη₂
  let A := max A₁ A₂
  have hA : 0 < A := (zero_lt_one.trans hA₁).trans_le (le_max_left _ _)
  obtain ⟨C,L₁,hup⟩ := hup A (le_max_left _ _)
  obtain ⟨L₂,hlo⟩ := hlo A (le_max_right _ _)
  have hlim : Tendsto (fun n : ℕ => A * (n:ℝ)^(-1/s)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 1/s by positivity)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero,neg_div] using hp.const_mul A
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  let L := max 1 (max L₁ (max L₂ L₃))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hl₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hl₂ : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right L₁ _).trans (le_max_right _ _))
  have hl₃ : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right L₁ _).trans (le_max_right _ _))
  let ℓ : ℝ := (L : ℝ)^(-1/s)
  let h := A*ℓ
  have hh : 0 < h := mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast hL) _)
  let π := paramLaw L (restrictDensity (restrictRadius false η) c)
    (restrictDensity (restrictRadius false η) c) ((L:ℝ)^(-D)) (C₀ η) (2*restrictRadius false η + 1)
  have hUP := hup L hl₁
  have hLO := hlo L hl₂
  dsimp only at hUP hLO
  obtain ⟨hπ,a,ha,haM,haK,haC⟩ := hUP
  obtain ⟨_,b,hb,hbM,hf,hEg,hEM,_,hmean,hblock,hE⟩ := hLO
  let pl := π.prod (ProbabilityTheory.uniformOn (univ : Set Bool))
  have he := endpoint_families_eq π hh.le ha hb
  have hKs : ∀ᵐ ϖ ∂π, tsupport (b ϖ (-h)) ⊆ K ∧ tsupport (fun z => b ϖ h (swapPhase hd z)) ⊆ K := by
    filter_upwards [he,haK] with ϖ hE hK
    rwa [← hE.1,← hE.2]
  have hCs : ∀ᵐ ϖ ∂π, ∀ z,
      b ϖ (-h) z ≤ (C*(L:ℝ)^((d:ℝ)/s-1)) * fCirc c c (G 0) U z ∧
      b ϖ h (swapPhase hd z) ≤ (C*(L:ℝ)^((d:ℝ)/s-1)) * fCirc c c (G 0) U z := by
    filter_upwards [he,haC] with ϖ hE hC
    rwa [← hE.1,← hE.2]
  exact ⟨⟨L,ℓ,h,hh,hL₃ L hl₃,π,hπ,b,hb,hbM,K,hK,hKp,hKs,_,hCs,hmean,hblock,hf,hEg,hEM,hL,Real.rpow_pos_of_pos (by exact_mod_cast hL) _,hE⟩⟩

/-- One block of order k controls every lower order by the exact marginal
identity, so the stage construction need not independently choose families. -/
theorem compact_stage_lower_KL {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (t : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hf : IsProbDensity f)
    (hG : ∀ᵐ ϖ ∂t.π, IsProbDensity (gZero G₀ t.ℓ ϖ)) (j : ℕ) (hj : j ≤ k) :
    klDiv (mixtureProduct (t.π.prod (ProbabilityTheory.uniformOn (univ : Set Bool)))
      (gBr hd t.sol t.h) j) (prodLaw f j) ≤ ENNReal.ofReal ε := by
  let π := t.π.prod (ProbabilityTheory.uniformOn (univ : Set Bool))
  have : IsProbabilityMeasure t.π := t.hπ
  have hp := endpoint_branch_probability hd hs hsd t.hpos t.π hG t.hsol
  have hpM : IsProbabilityMeasure (ProbabilityTheory.uniformOn (univ : Set Bool)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have : IsProbabilityMeasure π := by dsimp only [π]; infer_instance
  let G := gBr hd t.sol t.h
  have hg := measurable_g_joint hd t.hpos.le t.hsolM
  have hm (m : ℕ) : Measurable (fun ϖ => prodLaw (G ϖ) m) := measurable_pi_densMeas hg m
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hQ := mixtureProduct_probability π hp (j+n) (hm (j+n))
  have hP := LaneE.prodLaw_isProbabilityMeasure hf (j+n)
  have he := klDiv_map_le (mixtureProduct π G (j+n)) (prodLaw f (j+n))
    (show Measurable (fun (Z : Config d (j+n)) (i : Fin j) => Z (Fin.castAdd n i)) from
      measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  change klDiv (marg j n (mixtureProduct π G (j+n))) (marg j n (prodLaw f (j+n))) ≤ _ at he
  rw [mixtureProduct_marg π hp j n hm,LaneE.marg_prodLaw hf j n] at he
  exact he.trans t.hblock

end KineticRiesz.Impl.LaneH.SlowUltra
