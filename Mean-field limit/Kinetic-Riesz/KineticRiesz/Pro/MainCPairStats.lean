module
public import KineticRiesz.Pro.MainCHThird
public import KineticRiesz.Frozen.LaneC.Sec2.LemPair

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

noncomputable def BpCost (d : ℕ) (e r b h p : ℝ) (Cp : ℝ → ℝ) : ℝ :=
  Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
    h ^ (1 / p) * (h/r + b ^ (-(max (2 - 5 / (2 * p)) 0)))

/-- Time-wise bounds from lem:pair, with a single choice of the path in all clauses. -/
structure WindowBounds (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (T : ℝ≥0) (N : ℕ) (e c₀ r R b l h C : ℝ)
    (Cp : ℝ → ℝ) (Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d) : Prop where
  hr : 0 < r
  hr1 : r ≤ 1/2
  hR : 0 < R
  hR1 : R ≤ 1
  hh : 0 < h
  hh1 : h ≤ 1/4
  hl : 0 < l
  hlb : l ≤ b
  hb1 : b ≤ 1
  path : ∀ t ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (t-h) 0) t (Q t)
  B2 : ∀ t ∈ Icc (0:ℝ) T,
    let μ := densAt f t
    let cut := inRange1 N c₀ r
    eLpNorm (fun z => B K χ ψ f a r b l h cut Q (t,z)) 2 (μ.prod μ) +
      ENNReal.ofReal h * eLpNorm (fun z => A K χ ψ f a r b l h cut Q (t,z)) 2 (μ.prod μ) ≤
      ENNReal.ofReal (C * r ^ xStar e * Real.sqrt h)
  rows : ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase d,
    let U := B K χ ψ f a r b l h (inRange1 N c₀ r) Q
    eLpNorm (fun y => U (t,z,y)) 2 (densAt f t) +
      eLpNorm (fun y => U (t,y,z)) 2 (densAt f t) ≤
      ENNReal.ofReal (C * (a t z + b)⁻¹ * r ^ xStar e * Real.sqrt h)
  sup : ∀ t ∈ Icc (0:ℝ) T, (N : ℝ) ^ (-c₀) ≤ r → ∀ z,
    |B K χ ψ f a r b l h true Q (t,z)| ≤ C * r ^ (1 - alpha d e) / l
  Bp : ∀ t ∈ Icc (0:ℝ) T, ∀ p ∈ Ioo (1 : ℝ) 2,
    eLpNorm (fun z => ‖pairBVelDeriv K χ ψ f a r b l h
      (max (t-h) 0) t (inRange1 N c₀ r) (Q t) z‖)
      (ENNReal.ofReal p) ((densAt f t).prod (densAt f t)) ≤ ENNReal.ofReal (BpCost d e r b h p Cp)
  BpScore : ∀ t ∈ Icc (0:ℝ) T, r < (N:ℝ) ^ (-c₀) → ∀ p ∈ Ioo (1 : ℝ) 2,
    eLpNorm (fun z => ‖pairBScoreDeriv K χ ψ f a r b h (max (t-h) 0) t (Q t) z‖)
      (ENNReal.ofReal p) ((densAt f t).prod (densAt f t)) ≤
      ENNReal.ofReal (Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
        h ^ (1 / p) * b ^ (-(max (2 - 5 / (2 * p)) 0)))

theorem pair_windows (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ rbar →
      (N : ℝ) ^ (-c₁) ≤ (2 : ℝ) ^ (-(n : ℝ)) →
      let r := (2 : ℝ) ^ (-(n : ℝ))
      let R := r ^ (0.46 : ℝ)
      let b := bb d e κ N r
      let l := lam d e κ N r
      let h := h₀ * r ^ a
      ∃ Q, WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q := by
  classical
  obtain ⟨θP,hθP,hpair⟩ := lem_pair hd K s hs hK2 CK hKb hr w f₀ hw hf₀ a₀ Ca ha₀ T hT0 hT
    χ hχ ψ hψ f Φ hsol Z hZ
  obtain ⟨θT,hθT,hTab⟩ := table_facts hd hr
  let θ := min θP (min θT (1/2))
  refine ⟨θ,lt_min hθP (lt_min hθT (by norm_num)),fun e₂ xs h2 h5 => ?_⟩
  have hθ1 : θ ≤ θP := min_le_left _ _
  have hθ2 : θ ≤ θT := (min_le_right _ _).trans (min_le_left _ _)
  have hθ3 : θ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨εT,hεT,hT'⟩ := hTab e₂ xs
    (fun hd2 => ⟨(h2 hd2).1, by linarith [(h2 hd2).2.1], (h2 hd2).2.2⟩)
    (fun hd5 => ⟨(h5 hd5).1, by linarith [(h5 hd5).2.1], (h5 hd5).2.2⟩)
  obtain ⟨εP,hεP,hP'⟩ := hpair e₂ xs
    (fun hd2 => ⟨(h2 hd2).1, by linarith [(h2 hd2).2.1], (h2 hd2).2.2⟩)
    (fun hd5 => ⟨(h5 hd5).1, by linarith [(h5 hd5).2.1], (h5 hd5).2.2⟩)
  refine ⟨min εT εP,lt_min hεT hεP,fun ε hε e a c₀ c₁ c₂ hrow => ?_⟩
  obtain ⟨_,ha0,_,_,_,_,κT,hκT,hκT'⟩ :=
    hT' ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩ e a c₀ c₁ c₂ hrow
  obtain ⟨κP,hκP,hκP'⟩ := hP' ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩ e a c₀ c₁ c₂ hrow
  have hβ : 0 ≤ beta e := by
    unfold beta
    rcases hrow with ⟨hd2, he, -⟩ | ⟨-, he, -⟩ | ⟨-, he, -⟩ | ⟨hd5, he, -⟩ | ⟨hd6, he, -⟩
    · rw [he]; linarith [(h2 hd2).1]
    · rw [he]; norm_num
    · rw [he]; norm_num
    · rw [he]; have := (h5 (by omega)).2.1; linarith
    · rw [he]; have := (h5 (by omega)).2.1; linarith
  refine ⟨min κT κP,lt_min hκT hκP,fun κ hκ => ?_⟩
  obtain ⟨hk0,hk1⟩ := hκT' κ ⟨hκ.1,hκ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C,Cp,H,hH,hwin⟩ := hκP' κ ⟨hκ.1,hκ.2.trans_le (min_le_right _ _)⟩
  refine ⟨C,Cp,min H (1/4),lt_min hH (by norm_num),fun h₀ hh₀ => ?_⟩
  obtain ⟨rb,hrb,N₀,hscale⟩ := hwin h₀ ⟨hh₀.1,hh₀.2.trans (min_le_left _ _)⟩
  refine ⟨min rb (1/2),lt_min hrb (by norm_num),N₀,fun N hN₀ hN n hn hNr => ?_⟩
  intro r R b l h
  have hr0 : 0 < r := by unfold r; positivity
  have hr12 : r ≤ 1 / 2 := hn.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := by linarith
  have hR0 : 0 < R := Real.rpow_pos_of_pos hr0 _
  have hR1 : R ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hh0 : 0 < h := mul_pos hh₀.1 (Real.rpow_pos_of_pos hr0 a)
  have hh1 : h ≤ 1/4 := (mul_le_of_le_one_right hh₀.1.le
    (Real.rpow_le_one hr0.le hr1 ha0.le)).trans (hh₀.2.trans (min_le_right _ _))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl0 : 0 < l := mul_pos (inv_pos.2 hNpos) (Real.rpow_pos_of_pos hr0 _)
  have hl1 : l ≤ 1 := lam_le_one (by omega) hNr hk0 hk1
  have hlb : l ≤ b := lam_le_bb hl0.le hl1
  have hb1 : b ≤ 1 :=
    max_le (Real.rpow_le_one hr0.le hr1 hβ) (Real.rpow_le_one hl0.le hl1 (by norm_num))
  have hpath := hscale N hN₀ hN n (hn.trans (min_le_left _ _)) hNr
  choose Q hQ using fun t => hpath (projIcc 0 (T:ℝ) T.2 t) (projIcc 0 (T:ℝ) T.2 t).2
  refine ⟨Q,hr0,hr12,hR0,hR1,hh0,hh1,hl0,hlb,hb1,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro t ht
    have hp := hQ t
    have eq : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
    rw [eq] at hp
    obtain ⟨hP,_,hB2,hrows,hsup,_,hBp,hscore⟩ := hp
  · exact hP
  · exact hB2
  · exact hrows
  · exact hsup
  · exact hBp
  · exact fun hcut p hp => (hscore hcut p hp).2

#print axioms pair_windows
end KineticRiesz.Pro.MainC
