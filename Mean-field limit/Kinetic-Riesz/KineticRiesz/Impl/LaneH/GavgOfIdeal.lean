module

public import KineticRiesz.Impl.LaneH.GavgEnergyThm
public import KineticRiesz.Impl.LaneH.GavgEnergyAE
public import KineticRiesz.Impl.LaneH.IdealMajorant

/-! # Lane H conditional helper: lem:gavg from the eq:ideal output (G5-G12 assembled)
Author: worker-H (Claude Opus 5.5), 2026-12-14.
`gavg_U` (anchor clause (U): supports in `K_η` and `sol ≤ C_{η,A} L^{d/s-1} f°`) and `lem_gavg_v3_of_ideal`
(the full conclusion of `laneh.lem_gavg_v3`, with `C₀ = gavgC₀`), both CONDITIONAL on
`IdealMajorant s G positiveKind c p D (gavgC₀ d positiveKind c)` (interface d124f213).
Per reviewer C's condition (a): conditional helpers, never providers, no closure count. The anchor proof
discharges `IdealMajorant` by the separately named G4b theorem with the same `C₀` (condition (b)). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open KineticRiesz.LaneG (densLaw)
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

/-- One branch of the supremum bound: `sol(uℓ) ≤ L^{d/s-1} (S+1)` on the eq:ideal event. -/
theorem branch_sup_le {L : ℕ} (hL : 1 ≤ L) {ℓ u A r R B ε S : ℝ} (hℓ : ℓ = (L : ℝ) ^ (-1 / s))
    (hu : |u| ≤ A) {Gu : Phase d → ℝ} (hR : ∀ w ∈ tsupport Gu, ‖w‖ ≤ R) (hS : ∀ z, Gu z ≤ S)
    (hS0 : 0 ≤ S) (hε1 : ε ≤ 1) (hκB : (A * r + R + 1) * ℓ < 4 * B)
    {ϖ : Fin L → Pos d × Pos d} {f : Phase d → ℝ} {comp : Fin L → Phase d → ℝ}
    (hsum : ∀ z, f z = (1 / (L : ℝ)) * ∑ j, comp j z)
    (hball : ∀ j, ‖(ϖ j).2‖ ≤ r) (hsep : ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖)
    (hclose : ∀ j (y v : Pos d),
      |ℓ ^ d * comp j (ℓ • y, v) - Gu (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)| ≤ ε)
    (hsupp : ∀ j (y v : Pos d), comp j (ℓ • y, v) ≠ 0 → ∃ w ∈ tsupport Gu,
      ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ ε) :
    ∀ z, f z ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) := by
  have hℓ0 : 0 < ℓ := hℓ ▸ ell_pos hL s
  have hr : ∀ j, 0 ≤ r := fun j => (norm_nonneg _).trans (hball j)
  have hloc : ∀ j z, comp j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ (A * r + R + 1) * ℓ := fun j z hne => by
    refine (comp_loc hℓ0 hR (hball j) (hsupp j) z hne).trans ?_
    rw [mul_comm _ ℓ]
    refine mul_le_mul_of_nonneg_left ?_ hℓ0.le
    by_cases hL0 : Nonempty (Fin L)
    · have := hr hL0.some
      have : |u| * r ≤ A * r := mul_le_mul_of_nonneg_right hu this
      linarith
    · exact absurd ⟨⟨0, by omega⟩⟩ hL0
  have hsup : ∀ j z, comp j z ≤ (ℓ ^ d)⁻¹ * (S + 1) := fun j z => by
    refine (comp_le hℓ0 (fun y v => hS _) (hclose j) z).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (by positivity))
  intro z
  refine (sol_le_of_disjoint hsum ϖ hsep hκB hloc hsup (by positivity) z).trans (le_of_eq ?_)
  rw [← mul_assoc, hℓ, inv_mul_inv_pow_rpow (by omega) s]

theorem gavg_U (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uplus Uminus : Phase d → Pos d}
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus =
      (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {D : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s)
    (hI : IdealMajorant s G positiveKind c p D (gavgC₀ d positiveKind c)) :
    ∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
      K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
        let h : ℝ := A * ℓ
        let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
          (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D))
          (gavgC₀ d positiveKind c η) (2 * restrictRadius positiveKind η + 1)
        IsProbabilityMeasure π ∧
        ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
          (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) ∧
          (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
             tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
          (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
            sol ϖ h (swapPhase hd z) ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z) := by
  intro η hη0 hη1
  have hG0m : Measurable (G 0) := hG0.1.continuous.measurable
  have hG0nn : ∀ z, 0 ≤ G 0 z := hG0.2.2.1
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hUma : AEMeasurable Uminus (densMeas (G 0)) := hUmi.aemeasurable
  have : IsProbabilityMeasure ((densMeas (G 0)).map Uminus) :=
    (Measure.isProbabilityMeasure_map_iff hUma).2 inferInstance
  obtain ⟨Mp, hMp⟩ := hp.bdd
  have hpb : ∀ y, |p y| ≤ Mp := fun y => by rw [abs_of_nonneg (hp.1.1 y)]; exact hMp y
  have hfnn : ∀ z, 0 ≤ fCirc c p (G 0) Uminus z := fCirc_nonneg hc.1.1 hp.1.1 hG0nn
  obtain ⟨K, hK, hKpos, A₀, hA₀, hSK⟩ :=
    ideal_support hd hs hG0 hG hM hUp hUm hUpm hUmi hlaw hc hp hη0 hη1
  obtain ⟨m, hm0, hmK⟩ := exists_pos_le_fCirc hG0m hG0nn hUma hc.continuous hp.continuous hpb hK hKpos
  refine ⟨K, hK, hKpos, A₀, hA₀, fun A hA => ?_⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨εL, hεL, L₀, hIL⟩ := hI.out η hη0 hη1 A hA0
  obtain ⟨Sm, hSm0, hSm⟩ := packet_bdd hG (-A)
  obtain ⟨Sp, hSp0, hSp⟩ := packet_bdd hG A
  obtain ⟨Rm, hRm0, hRm⟩ := packet_tsupport_bdd hs hG0.2.1 hG (-A)
  obtain ⟨Rp, hRp0, hRp⟩ := packet_tsupport_bdd hs hG0.2.1 hG A
  set S := max Sm Sp
  set Ru := max Rm Rp
  set r := restrictRadius positiveKind η
  set κ := A * r + Ru + 1
  refine ⟨(S + 1) / m, ?_⟩
  have E1 : ∀ᶠ L : ℕ in atTop, εL L ≤ 1 :=
    (hεL.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have E2 : ∀ᶠ L : ℕ in atTop, κ * (L : ℝ) ^ (-1 / s) / (4 * (L : ℝ) ^ (-D)) < 1 :=
    (tendsto_theta hDs κ).eventually (gt_mem_nhds one_pos)
  have E3 := gavg_isProbabilityMeasure (by omega) hc hp hη0 hη1 D hD
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and ((hSK A hA εL hεL).and
    (eventually_ge_atTop (max L₀ 1))))))
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hεL1, hθ, hπ, hS', hLL⟩ := hL₁ L hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLL
  intro ℓ h π
  obtain ⟨sol, comp, f1, f2, f3, f4, f5, f6⟩ := hIL L ((le_max_left _ _).trans hLL)
  have hℓ0 : 0 < ℓ := ell_pos hL1 s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hB : 0 < (L : ℝ) ^ (-D) := Real.rpow_pos_of_pos hLpos _
  have hκB : κ * ℓ < 4 * (L : ℝ) ^ (-D) := by
    have := (div_lt_one (by positivity)).1 hθ
    simpa using this
  refine ⟨hπ, sol, f1, f2, hS' (L ^ (-D)) _ _ sol comp f3 f6, ?_⟩
  have hball := ae_paramLaw_ball (L := L) r c p ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η) (2 * r + 1)
  have hsep := ae_paramLaw_sep (L := L) (restrictDensity r c) (restrictDensity r p)
    ((L : ℝ) ^ (-D)) (gavgC₀ d positiveKind c η) (2 * r + 1)
  filter_upwards [f3, f5, f6, hball, hsep, hS' (L ^ (-D)) _ _ sol comp f3 f6] with
    ϖ h3 h5 h6 h7 h8 h9
  have hh0 : 0 ≤ h := by positivity
  have hth : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hmh : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hmA : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hpA : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
  have htm : -A * ℓ = -h := by simp only [h, neg_mul]
  have hS1 : 0 ≤ S + 1 := by positivity
  have hLe : 0 ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) := Real.rpow_nonneg hLpos.le _
  -- the two branch bounds
  have bm : ∀ z, sol ϖ (-h) z ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) := by
    have := branch_sup_le (u := -A) (A := A) (r := r) (R := Ru) (S := S) (ε := εL L)
      (comp := fun j => comp ϖ j (-A * ℓ)) (f := sol ϖ (-A * ℓ)) hL1 rfl (by rw [abs_neg, abs_of_pos hA0])
      (fun w hw => (hRm w hw).trans (le_max_left _ _)) (fun z => (le_abs_self _).trans
        ((hSm z).trans (le_max_left _ _))) (by positivity) hεL1 hκB
      (fun z => by rw [htm]; exact h3 _ hmh z) (fun j => (h7 j).2) h8
      (fun j y v => h5 j (-A) hmA y v) (fun j y v hne => h6 j (-A) hmA y v hne)
    rwa [htm] at this
  have bp : ∀ z, sol ϖ h z ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) :=
    branch_sup_le (u := A) (A := A) (r := r) (R := Ru) (S := S) (ε := εL L)
      (comp := fun j => comp ϖ j (A * ℓ)) (f := sol ϖ (A * ℓ)) hL1 rfl (le_of_eq (abs_of_pos hA0))
      (fun w hw => (hRp w hw).trans (le_max_right _ _)) (fun z => (le_abs_self _).trans
        ((hSp z).trans (le_max_right _ _))) (by positivity) hεL1 hκB
      (fun z => h3 _ hth z) (fun j => (h7 j).2) h8
      (fun j y v => h5 j A hpA y v) (fun j y v hne => h6 j A hpA y v hne)
  have key : ∀ (F : Phase d → ℝ), tsupport F ⊆ K →
      (∀ z, F z ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1)) → ∀ z,
        F z ≤ (S + 1) / m * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z := by
    intro F hFK hF z
    by_cases hz : F z = 0
    · rw [hz]; exact mul_nonneg (mul_nonneg (div_nonneg hS1 hm0.le) hLe) (hfnn z)
    · have hzK : z ∈ K := hFK (subset_tsupport _ hz)
      refine (hF z).trans ?_
      have h1 : 1 ≤ fCirc c p (G 0) Uminus z / m := (one_le_div hm0).2 (hmK z hzK)
      calc (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) = (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) * 1 :=
            (mul_one _).symm
        _ ≤ (L : ℝ) ^ ((d : ℝ) / s - 1) * (S + 1) * (fCirc c p (G 0) Uminus z / m) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hLe hS1)
        _ = (S + 1) / m * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z := by ring
  intro z
  exact ⟨key (sol ϖ (-h)) h9.1 bm z,
    key (fun z => sol ϖ h (swapPhase hd z)) h9.2 (fun z => bp _) z⟩

/-- lem:gavg (anchor conclusion, C₀ = gavgC₀), CONDITIONAL on the eq:ideal output `hI`. Not a provider. -/
theorem lem_gavg_v3_of_ideal (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    -- the packet of lem:packet (context, l.7656): exactly lem_packet's conclusion clauses (variance clause omitted)
    (G : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (Uplus Uminus : Phase d → Pos d)
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hρ : ∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    (hmean : ∫ z, Uminus z ∂(densMeas (G 0)) = 0)
    -- the radial densities c, p of one of the two kinds (l.7659-7660)
    (positiveKind : Bool) (c p : Pos d → ℝ)
    (hcp : (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))))
    -- the exponent D of B = L^{-D} (l.7676)
    (D : ℝ) (hD : 1 / (d : ℝ) < D ∧ D < 1 / s)
    -- CONDITIONAL premise (C's condition (a)): the eq:ideal output at C₀ = gavgC₀; discharged by G4b
    (hI : IdealMajorant s G positiveKind c p D (gavgC₀ d positiveKind c)) :
    ∃ C₀ : ℝ → ℝ, (∀ η : ℝ, 0 < C₀ η) ∧
    -- (U) supports in a common compact K_η ⊆ {f° > 0} and the supremum bound C_{η,A} L^{d/s-1}
    (∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
      K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
        let h : ℝ := A * ℓ
        let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
          (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
          (2 * restrictRadius positiveKind η + 1)
        IsProbabilityMeasure π ∧
        ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
          (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) ∧
          (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
             tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
          (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
            sol ϖ h (swapPhase hd z) ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z)) ∧
    -- (L) the iterated limits: η ↓ 0, then A → ∞, then L → ∞
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
        let h : ℝ := A * ℓ
        let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
          (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
          (2 * restrictRadius positiveKind η + 1)
        IsProbabilityMeasure π ∧
        ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
          (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) ∧
          let g : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ := fun ϖ =>
            if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)
          let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
          VlasovEnergyFinite s (fCirc c p (G 0) Uminus) ∧
          (∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)) ∧
          Measurable (fun ϖ => vlasovEnergy s (g ϖ)) ∧
          Measurable (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)) ∧
          (∀ z, ∫⁻ ϖ, ENNReal.ofReal (g ϖ z) ∂PL ≤ ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) ∧
          klDiv (PL.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)))
            (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε ∧
          ∫⁻ ϖ, ‖vlasovEnergy s (g ϖ) - vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ ∂PL ≤
            ENNReal.ofReal ε) := by
  have hc : RadialKind positiveKind c := hcp c (by simp)
  have hp : RadialKind positiveKind p := hcp p (by simp)
  have hs' : 0 < s ∧ s < d := ⟨hs, hsd⟩
  have hC₀ := delC₀_le_gavgC₀ (d := d) positiveKind c
  refine ⟨gavgC₀ d positiveKind c, gavgC₀_pos positiveKind c,
    gavg_U hd hs' hG0 hG hM hUp hUm hUpm hUmi hlaw hc hp hD.1 hD.2 hI, ?_⟩
  intro k ε hε
  have hG0m : Measurable (G 0) := hG0.1.continuous.measurable
  have hG0nn : ∀ z, 0 ≤ G 0 z := hG0.2.2.1
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hUma : AEMeasurable Uminus (densMeas (G 0)) := hUmi.aemeasurable
  obtain ⟨M, hMM⟩ := hM
  have hfin : VlasovEnergyFinite s (fCirc c p (G 0) Uminus) :=
    vlasovEnergyFinite_fCirc (by omega) hs hsd hc hp hG0.2.2 hG0m hUma
      (norm_Uminus_le_of_ne_zero hMM hUm)
  obtain ⟨η₀, hη₀, hη₀1, hη⟩ := iter_and
    (gavg_mean hd hs' hG0 hG ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hD.1 hC₀ ε hε)
    (iter_and
      (gavg_block hd hs' hG0 hG ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hD.1 hD.2 hC₀ k ε hε)
      (gavg_energy hd hs' hG0 hG hρ ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hD.1 hD.2 hC₀ ε hε))
  refine ⟨η₀, hη₀, fun η hη0 hηlt => ?_⟩
  have hη1 : η < 1 := lt_of_lt_of_le hηlt hη₀1
  obtain ⟨A₁, hA₁, hA⟩ := hη η hη0 hηlt
  obtain ⟨K, hK, -, A₂, hA₂, hSK⟩ :=
    ideal_support hd hs' hG0 hG ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hη0 hη1
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), fun A hA' => ?_⟩
  have hA0 : 0 < A := by linarith [le_max_left A₁ A₂]
  obtain ⟨εL, hεL, L₀, hIL⟩ := hI.out η hη0 hη1 A hA0
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    ((hA A ((le_max_left _ _).trans hA') εL hεL).and
      ((hSK A ((le_max_right _ _).trans hA') εL hεL).and
        ((gavg_isProbabilityMeasure (by omega) hc hp hη0 hη1 D hD.1).and
          (eventually_ge_atTop (max L₀ 1)))))
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hN, hS', hπ, hLL⟩ := hL₁ L hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLL
  intro ℓ h π
  obtain ⟨sol, comp, f1, f2, f3, f4, f5, f6⟩ := hIL L ((le_max_left _ _).trans hLL)
  have hℓ0 : 0 < ℓ := ell_pos hL1 s
  have hh0 : 0 ≤ h := by positivity
  have hgm := measurable_g_joint hd hh0 f2
  have := hπ
  refine ⟨hπ, sol, f1, f2, ?_⟩
  intro g PL
  exact ⟨hfin, ae_vlasovEnergyFinite_gBr hd hs hsd π hh0 f1 hK (hS' _ _ _ sol comp f3 f6),
    measurable_vlasovEnergy hgm s, measurable_pi_densMeas hgm k,
    hN.1 sol comp f2 f3 f5 f6, hN.2.1 sol comp hπ f2 f3 f4 f5 f6,
    hN.2.2 sol comp hπ f2 f3 f4 f5 f6⟩

end KineticRiesz.Impl.LaneH
