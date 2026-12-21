module
public import KineticRiesz.Frozen.LaneC.Sec2.LemFieldderV2
public import KineticRiesz.Frozen.LaneC.Sec2.PropGradient
public import KineticRiesz.Pro.MainCOmit
public import KineticRiesz.Pro.MainCFirstAll
public import KineticRiesz.Pro.MainCAllPowers

/-! Simultaneous field derivative and gradient thresholds. The conclusions
retain all hit kinds, deletions, matrices and weights in the three statements.
The same n₀ fixes the radius in both. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats


open Classical in
def shiftBounds (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) (T : ℝ≥0)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (xs e a c₀ c₁ c₂ κ δ h₀ p : ℝ) (n₀ N₀ : ℕ) : Prop :=
  3 ≤ d ∧ d ≤ 5 →
  (∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let Pf : Config d N → Pos d := fun Z =>
          if (N : ℝ) ^ (-c₁) ≤ r then Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t
          else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u
        (∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N,
          DifferentiableAt ℝ (fun v : Pos d => Pf (Function.update Z k ((Z k).1, v))) (Z k).2) ∧
        ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
            H ^ 2 / N * (r + (t - u)) ^ (-α) + 1 / N))) ∧
  (∃ C : ℝ, ∃ γ > (0 : ℝ),
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ del : Finset (Fin N), del.card ≤ 2 →
      ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let u₀ : ℝ := max (t - h) 0
        let keep : Finset (Fin N) := Finset.univ \ del
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        let Zp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
        let Bp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
        let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
        ((N : ℝ) ^ (-c₁) ≤ r →
          ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
            (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool, ∀ ζ ∈ Icc (0 : ℝ) 1,
            eLpNorm (Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient) 2
                (densAtN f t N) ≤ ENNReal.ofReal (C * Dp * (Λ + Bp + r * H ^ e)) ∧
              C * Dp * (Λ + Bp + r * H ^ e) ≤ C * (N : ℝ) ^ (-γ)) ∧
        (r < (N : ℝ) ^ (-c₁) → ∀ retain : Bool, ∀ Zfix : Config d N,
            eLpNorm (fun Z => Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep
                (if retain then Finset.univ else keep) ξ (fun k => if k ∈ del then Zfix k else Z k)) 2
                (densAtN f t N) ≤
              ENNReal.ofReal (C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ))) ∧
            C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ)) ≤ C * (N : ℝ) ^ (-γ))) ∧
  (∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1-p⁻¹)) +
            1 / N * (r + (t - u)) ^ (-α)))) ∧
        (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i - Bfield K χ r₀ M δ H α f Zf Finset.univ Z i j t t‖)
                ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (M ^ (rho d e) +
            1 / N * (r + (t - u)) ^ (-α)))))

theorem shifted_inputs (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∀ p : ℝ, 1 < p → p ≤ 2 → (1+s)*p < d →
    ∃ Nmin : ℕ, ∀ N₀ ≥ Nmin, shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p n₀ N₀ := by
  by_cases hd35 : 3 ≤ d ∧ d ≤ 5
  · obtain ⟨θD,hθD,D⟩ := lem_fieldder_v2 hd hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀
      a₀ Ca ha₀ T hT0 hT χ hχ ψ hψ f Φ hsol Z hZ
    obtain ⟨θG,hθG,G⟩ := prop_gradient hd hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀
      a₀ Ca ha₀ T hT0 hT χ hχ ψ hψ f Φ hsol Z hZ
    obtain ⟨θO,hθO,O⟩ := main_omit hd hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀
      a₀ Ca ha₀ T hT0 hT χ hχ ψ hψ f Φ hsol Z hZ
    refine ⟨min θD (min θG θO),lt_min hθD (lt_min hθG hθO),fun e₂ xs h₂ h₅ => ?_⟩
    obtain ⟨εD,hεD,D⟩ := D e₂ xs (fun h => by omega) (fun h => ⟨(h₅ h).1,
      (lt_min_iff.mp (h₅ h).2.1).1,(h₅ h).2.2⟩)
    obtain ⟨εG,hεG,G⟩ := G e₂ xs (fun h => by omega) (fun h => ⟨(h₅ h).1,
      (lt_min_iff.mp (lt_min_iff.mp (h₅ h).2.1).2).1,(h₅ h).2.2⟩)
    obtain ⟨εO,hεO,O⟩ := O e₂ xs (fun h => by omega) (fun h => ⟨(h₅ h).1,
      (lt_min_iff.mp (lt_min_iff.mp (h₅ h).2.1).2).2,(h₅ h).2.2⟩)
    refine ⟨min εD (min εG εO),lt_min hεD (lt_min hεG hεO),fun ε hε e a c₀ c₁ c₂ hrow => ?_⟩
    obtain ⟨κD,hκD,D⟩ := D ε ⟨hε.1,(lt_min_iff.mp hε.2).1⟩ e a c₀ c₁ c₂ hrow
    obtain ⟨κG,hκG,G⟩ := G ε ⟨hε.1,(lt_min_iff.mp (lt_min_iff.mp hε.2).2).1⟩ e a c₀ c₁ c₂ hrow
    obtain ⟨κO,hκO,O⟩ := O ε ⟨hε.1,(lt_min_iff.mp (lt_min_iff.mp hε.2).2).2⟩ e a c₀ c₁ c₂ hrow
    refine ⟨min κD (min κG κO),lt_min hκD (lt_min hκG hκO),fun κ hκ => ?_⟩
    obtain ⟨δD,hδD,D⟩ := D κ ⟨hκ.1,(lt_min_iff.mp hκ.2).1⟩
    obtain ⟨δG,hδG,G⟩ := G κ ⟨hκ.1,(lt_min_iff.mp (lt_min_iff.mp hκ.2).2).1⟩
    obtain ⟨δO,hδO,O⟩ := O κ ⟨hκ.1,(lt_min_iff.mp (lt_min_iff.mp hκ.2).2).2⟩
    refine ⟨min δD (min δG δO),lt_min hδD (lt_min hδG hδO),fun δ hδ => ?_⟩
    obtain ⟨HD,hHD,D⟩ := D δ ⟨hδ.1,(lt_min_iff.mp hδ.2).1⟩
    obtain ⟨HG,hHG,G⟩ := G δ ⟨hδ.1,(lt_min_iff.mp (lt_min_iff.mp hδ.2).2).1⟩
    obtain ⟨HO,hHO,O⟩ := O δ ⟨hδ.1,(lt_min_iff.mp (lt_min_iff.mp hδ.2).2).2⟩
    refine ⟨min HD (min HG HO),lt_min hHD (lt_min hHG hHO),fun h₀ hh₀ => ?_⟩
    obtain ⟨rD,hrD,D⟩ := D h₀ ⟨hh₀.1,(le_min_iff.mp hh₀.2).1⟩
    obtain ⟨rG,hrG,G⟩ := G h₀ ⟨hh₀.1,(le_min_iff.mp (le_min_iff.mp hh₀.2).2).1⟩
    obtain ⟨rO,hrO,O⟩ := O h₀ ⟨hh₀.1,(le_min_iff.mp (le_min_iff.mp hh₀.2).2).2⟩
    refine ⟨min rD (min rG rO),lt_min hrD (lt_min hrG hrO),fun n₀ hn p hp hp2 hpd => ?_⟩
    obtain ⟨ND,CD,D⟩ := D n₀ (le_min_iff.mp hn).1
    obtain ⟨NG,CG,γ,hγ,G⟩ := G n₀ (le_min_iff.mp (le_min_iff.mp hn).2).1
    have O := O n₀ (le_min_iff.mp (le_min_iff.mp hn).2).2
    obtain ⟨NO,CO,O⟩ := O p hp hp2 hpd
    refine ⟨max ND (max NG NO),fun N₀ hN₀ _ => ?_⟩
    obtain ⟨hd',hg'⟩ := max_le_iff.mp hN₀
    exact ⟨⟨CD,fun N hN => D N (hd'.trans hN)⟩,⟨CG,γ,hγ,fun N hN => G N ((max_le_iff.mp hg').1.trans hN)⟩,
      ⟨CO,fun N hN => O N ((max_le_iff.mp hg').2.trans hN)⟩⟩
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ =>
      ⟨1,zero_lt_one,fun _ _ => ⟨1,zero_lt_one,fun _ _ => ⟨1,zero_lt_one,fun _ _ =>
      ⟨1,zero_lt_one,fun _ _ _ _ _ _ => ⟨0,fun _ _ h => (hd35 h).elim⟩⟩⟩⟩⟩⟩⟩

#print axioms shifted_inputs
end KineticRiesz.Pro.MainC
