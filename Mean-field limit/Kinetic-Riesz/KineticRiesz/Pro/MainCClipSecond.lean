module
public import KineticRiesz.Pro.MainCClipSecondScale

/-! Second-range clipping of the force statistic. Combine deleted
projection and displacement tails, then sum at fixed m. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {s CK Ca : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ r c q g L U : ℝ}

theorem mid_primitive_clipping_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    {κ p ξ γ : ℝ} (hκ : 0 < κ) (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ)) ≤ 1/2 →
    ∀ {N₀ : ℕ}, shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ →
    ∀ {C : ℝ} {Cp : ℝ → ℝ} {Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀*r^a) C Cp (Q N n)) →
    ∀ m : ℕ, 1 ≤ m →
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
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₁ \ kept i N₀ N c₀),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0) := by
  by_cases hd35 : 3 ≤ d ∧ d ≤ 5
  · obtain ⟨δ₁,hδ₁,htail⟩ :=
      Mid.displacement_tail hd35 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hx hrow
    obtain ⟨δ₂,hδ₂,hclip⟩ :=
      mid_clip_at hd35 hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hx hrow hpow
    obtain ⟨H₀,hH₀,hraw⟩ :=
      mid_plain_raw hd35.1 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hpow
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun δ hδ => ⟨min H₀ 1,lt_min hH₀ one_pos,?_⟩⟩
    intro h₀ hh₀ i hi N₀ hshift C Cp Q hQ m hm r c M H U P S
    obtain ⟨hδ',hδ''⟩ := lt_min_iff.mp hδ.2
    obtain ⟨hh',hh''⟩ := le_min_iff.mp hh₀.2
    obtain ⟨A,u,hA,hu,hA'⟩ := hraw h₀ ⟨hh₀.1,hh'⟩
    obtain ⟨B',v,hB,hv,hB'⟩ := htail δ ⟨hδ.1,hδ'⟩ h₀ ⟨hh₀.1,hh''⟩ i hi hκ hpow hshift
    obtain ⟨D,z,hz,hD⟩ := hclip δ ⟨hδ.1,hδ''⟩ h₀ ⟨hh₀.1,hh''⟩ i (A+B') (min u v)
      (add_nonneg hA hB) (lt_min hu hv)
    refine force_clip_sum_decay hK2 hf₀ hsol hχ (S:=S) (C:=D) (hpow.hc.trans_le hpow.hc1) hz ?_
    filter_upwards [hD,hB'] with N hDN hBN
    intro n hn
    obtain ⟨hn₁,hn₀⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN,hN₀,hin,hr₁⟩ := mem_kept.mp hn₁
    have hr₀ : r n < (N:ℝ)^(-c₀) :=
      lt_of_not_ge fun h => hn₀ (mem_kept.mpr ⟨hN,hN₀,hin,h⟩)
    have hrp : 0 < r n := by unfold r; positivity
    have hL : (r n)^ξ ≤ amplitude ξ m n :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)
    have hcut : inRange1 N c₀ (r n) = false := by simp [inRange1,not_le.mpr hr₀]
    have hq := hQ N n hn₁
    have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    refine ⟨hr₁,?_⟩
    intro t ht
    dsimp only [S,P,U]
    rw [hcut]
    refine hDN hN hr₁ hr₀ hq t ht _ hL ?_
    intro del hdel
    have h₁ := hA' hN hr₁ hr₀ hq t ht (Finset.univ \ del)
    have h₂ := hBN hN n hin hr₁ hr₀ t ht del hdel
    exact mid_plain_pair hN1 (show 0 < (r n)^ξ by positivity) hA hB (fun _ => rfl) h₁ h₂
  · have hc : c₁ = c₀ := by
      rcases hrow with ⟨_,_,_,_,h₁,_⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨_,_,_,_,h₁,_⟩
      · exact h₁
      · omega
      · omega
      · omega
      · exact h₁
    refine ⟨1,one_pos,fun δ _ => ⟨1,one_pos,?_⟩⟩
    intro h₀ _ i _ N₀ _ C Cp Q _ m _ r c M H U P S
    simp [hc]

#print axioms mid_primitive_clipping_sum
end KineticRiesz.Pro.MainC
