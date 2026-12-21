module
public import KineticRiesz.Pro.MainCEqualClip
public import KineticRiesz.Pro.MainCMidMean
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {s CK Ca : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {e : ℝ}

open KineticRiesz.Impl.LaneD.PairParams

theorem mid_clip_of_primitive (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    {κ p ξ γ : ℝ} (hκ : 0 < κ) (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∀ (δ : ℝ) (i N₀ : ℕ),
    ∀ {C : ℝ} {Cp : ℝ → ℝ} {Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀*r^a) C Cp (Q N n)) →
    ∀ m : ℕ,
      let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
      let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
      let M := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
      let H := fun (N n : ℕ) => (N:ℝ)^(-shiftQ d xs c₀ c₁ (c N n))
      let U := fun (N n : ℕ) => B K χ ψ f (aAt a₀ Zf) (r n) (bb d e κ N (r n))
        (lam d e κ N (r n)) (h₀*(r n)^a) (inRange1 N c₀ (r n)) (Q N n)
      let P := fun N n => project (fun t => densMeas (f t)) (U N n)
      let S := fun (N n : ℕ) (z : ℝ × Config d N) =>
        mid K χ ψ (r i) (M N n) δ (H N n) (alpha d e) (r n) (bb d e κ N (r n))
          (h₀*(r n)^a) f a₀ Zf Finset.univ (fun t p => P N n (t,p)) z.1 z.2
      (Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₁ \ kept i N₀ N c₀),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0)) →
      let R := fun n => (r n) ^ (0.46:ℝ)
      let W := activeCanon K χ ψ e c₀ c₁ κ a h₀ f (aAt a₀ Zf) T Q i N₀
      let E := fun N n => principal K χ (R n) f (U N n)
      let Df := fun N n => defect K χ (R n) f (U N n)
      let η := fun N n t => scalar N (densMeas (f t)) (E N n t) +
        scalar N (densMeas (f t)) (Df N n t)
      let Y := fun (N n : ℕ) => Mid.Y (N := N) K χ ψ (r i) (M N n) δ (H N n)
        (alpha d e) (r n) (bb d e κ N (r n)) f a₀ Zf (h₀ * (r n)^a)
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
        ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀,
          clipLoss (amplitude ξ m n) (scaleForce K χ f (W N) (η N) n t z)
            ((pairStatistic (N:=N) (P N n) + Y N n) (t,z)) ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨H₁,hH₁,hm⟩ := mid_mean_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hpow hκ.le
  refine ⟨H₁,hH₁,?_⟩
  intro h₀ hh₀ δ i N₀ C Cp Q hQ m r c M H U P S hclip R W E Df η Y
  have hw' := mid_canon_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    hpow.toFirstPowers hh₀.1 hQ
  refine mid_clip_transfer (χ:=χ) (η:=η) (W:=W) (S:=S) (U:=fun N n => pairStatistic (N:=N) (P N n) + Y N n)
    (D:=fun N => kept i N₀ N c₁ \ kept i N₀ N c₀) (l:=amplitude ξ m)
    hf₀ hsol ?_ ?_ (hm h₀ hh₀ i N₀ C Cp Q hQ) hw' hclip
  · intro N n hn
    exact canon_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ (e:=e) hQ N n
  · intro N n hn t ht z
    have hn₁ := (Finset.mem_sdiff.mp hn).1
    have hN := (mem_kept.mp hn₁).1
    have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hq := hQ N n hn₁
    exact mid_eq_pair_Y hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      (by unfold r; positivity : 0 < r i) (by unfold M; positivity : 0 < M N n) δ
      (by unfold H; positivity : 0 < H N n) (alpha d e) hq.hr
      ⟨hq.hl.trans_le hq.hlb,hq.hb1⟩ ht hq.hh (P N n) z

#print axioms mid_clip_of_primitive
end KineticRiesz.Pro.MainC.Equal
