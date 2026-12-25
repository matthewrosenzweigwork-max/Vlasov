module
public import KRStatements05
public import KineticRiesz.Frozen.LaneH.LemGavgV3
public import KineticRiesz.Frozen.LaneH.LemGavgLiteralV3
public import KineticRiesz.Frozen.LaneH.LemGavgLiteralOfForallV3
public import KineticRiesz.Frozen.LaneH.LemPacket
public import KineticRiesz.Frozen.LaneA.LemLocal

section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR05.smooth_ext_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR05.smooth_iff]

end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:gavg, ∀-packet form (RULED strengthening admissible per C; helper, not the anchor) -/
theorem lem_gavg_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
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
    (D : ℝ) (hD : 1 / (d : ℝ) < D ∧ D < 1 / s) :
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
            ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_v3 | (apply KineticRiesz.LaneH.lem_gavg_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:gavg, literal contextual form (R-H5 default anchor): the packet is lem:packet's (same witnesses) -/
theorem lem_gavg_literal_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2 ∂(densMeas (G 0)) ∧
      ∀ positiveKind : Bool, ∀ c p : Pos d → ℝ,
      (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))) →
      ∀ D : ℝ, 1 / (d : ℝ) < D ∧ D < 1 / s →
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
              ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_literal_v3 | (apply KineticRiesz.LaneH.lem_gavg_literal_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_literal_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- composition witness: the ∀-packet form together with `lem_packet` yields the literal form (sorry-free body). -/
theorem lem_gavg_literal_of_forall_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2 ∂(densMeas (G 0)) ∧
      ∀ positiveKind : Bool, ∀ c p : Pos d → ℝ,
      (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))) →
      ∀ D : ℝ, 1 / (d : ℝ) < D ∧ D < 1 / s →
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
              ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 | (apply KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:packet; "defined for all real times" = on every [a,b] ∋ 0, with R-6b uniqueness there -/
theorem lem_packet (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩) ^ 2 ∂(densMeas (G 0)) :=
  by
    first | exact KineticRiesz.LaneH.lem_packet | (apply KineticRiesz.LaneH.lem_packet <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_packet <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem bwd_eq {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) :
    smoothLifespanBwd s κ f₀ = KineticRiesz.smoothLifespanBwd s κ f₀ := by
  simp only [smoothLifespanBwd, KineticRiesz.smoothLifespanBwd, PalomarKR05.smooth_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem fwd_eq {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) :
    smoothLifespanFwd s κ f₀ = KineticRiesz.smoothLifespanFwd s κ f₀ := by
  simp only [smoothLifespanFwd, KineticRiesz.smoothLifespanFwd, PalomarKR05.smooth_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal SchwartzMap
/-- lem:local (source l.9599-9607; proof l.9608-9838), candidate v3 for freezing.
Rulings: R-A1 (literal "fixed finite interval containing zero": `[a,b]` with `a ≤ 0 ≤ b`),
R-A2 (`d = 1` allowed for `s > 0`), R-A3 (every coupling `κ`), R-A8 (two-sided local existence
on `[-τ,τ]` and backward lifespan, a ruled strengthening), R-A13 ("divergence" = unboundedness
on the lifespan), D-1 fix (clauses (1b) and (2) take `a ≤ 0 → 0 ≤ b`), R-6b amended template
for (1a), (3b) and (4). CONCL reads `f`, `Φ` only at times in the class interval (W-6b).
R-A14 concerns rem:stability only; R-A15 (`s < d - 1` standing) concerns App. B.1-B.2 only;
lem:local has its own range (l.9594, l.9600). The body is a candidate `sorry`. -/
theorem lem_local {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)) :=
  by
    first | exact KineticRiesz.lem_local | (apply KineticRiesz.lem_local <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff, PalomarKR05.bwd_eq, PalomarKR05.fwd_eq] at *; apply KineticRiesz.lem_local <;> assumption)
end PalomarKR05
end
end
