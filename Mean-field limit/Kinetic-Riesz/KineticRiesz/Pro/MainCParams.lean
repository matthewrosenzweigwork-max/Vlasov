module
public import KineticRiesz.Pro.MainCDecay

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

/-- The constants needed before selecting the time window prefactor
and the first retained dyadic scale. -/
structure FirstPowers (d : ℕ) (s e a c₀ c₁ c₂ κ p ξ γ : ℝ) : Prop where
  hα : 1 + s ≤ alpha d e
  ha : 0 < a
  hxa : a < 2 * xStar e
  hc : 0 < c₀
  hc1 : c₀ ≤ c₁
  hc2 : c₁ ≤ c₂
  htail : 1 < c₂ * rho d e
  hlam : c₂ * (alpha d e - 1 + κ) < 1
  hfloor : 0 < 2 * xStar e - κ
  hp : p ∈ Ioo (1:ℝ) 2
  hpd : (1+s)*p < d
  hξ : 0 < ξ
  hξκ : 2 * ξ ≤ κ
  hxξ : 2 * ξ < xStar e + a/2
  hγ : 0 < γ
  hbound : ∀ c ∈ Icc (0:ℝ) c₁, scorePowP d e a (1/p) κ c ≤ -γ ∧ allmomPowP d e a κ ξ c ≤ -γ
  hcoarse : d ≠ 3 → ∀ c ∈ Icc (0:ℝ) c₀, coarsePowP d e a (1/p) c ≤ -γ
  hmixed : d = 3 → ∀ c ∈ Icc (0:ℝ) c₀,
    invSpeedPowP d e a (1/p) c ≤ -γ ∧ mixedPowP e a (1/p) c ≤ -γ

theorem choose_p (hd : 2 ≤ d) {s e t : ℝ} (hα : 1 + s ≤ alpha d e)
    (ht : theta d e < t) (ht0 : 1/2 < t) (ht1 : t < 1) :
    ∃ p ∈ Ioo (1:ℝ) 2, (1+s)*p < d ∧ 1/p = t := by
  have ht' : 0 < t := by linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [theta,div_lt_iff₀ hd'] at ht
  refine ⟨1/t,⟨(lt_div_iff₀ ht').2 (by linarith),(div_lt_iff₀ ht').2 (by linarith)⟩,?_,by simp⟩
  rw [← mul_div_assoc,div_lt_iff₀ ht']
  linarith

theorem choose_powers (hd : 2 ≤ d) {s : ℝ} (hr : EqRange d s) {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    ∃ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) ∧
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) ∧
    ∀ ε₁ > 0, ∃ ε ∈ Ioo (0:ℝ) ε₁, ∃ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ ∧
    ∀ κ₁ > 0, ∃ κ ∈ Ioo (0:ℝ) κ₁, ∃ p ξ γ : ℝ, FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ := by
  rcases hr with ⟨h₂,hs⟩ | ⟨h₃,hs⟩ | ⟨h₄,hs⟩ | ⟨h₅,hs⟩

  · subst d
    obtain ⟨e₀,he₀,h2⟩ := perturb_d2
    obtain ⟨e,he,he',heα⟩ := range_d2 s hs (max e₀ (5 - Real.sqrt 22 - θ₁)) (max_lt he₀ (by linarith))
    have hα : 1+s ≤ alpha 2 e := by linarith
    have hse : s ≤ e := by norm_num [alpha] at heα; linarith
    refine ⟨e,0,fun _ => ⟨hse,(max_lt_iff.mp he).2,he'⟩,by norm_num,fun ε₁ hε₁ => ?_⟩
    obtain ⟨ε₀,hε₀,hε'⟩ := h2 e (max_lt_iff.mp he).1 he'
    obtain ⟨ε,hε,hεlim⟩ := exists_between (lt_min hε₀ (lt_min hε₁ (by norm_num : (0:ℝ)<1/1000)))
    obtain ⟨hε₀',hl⟩ := lt_min_iff.mp hεlim
    obtain ⟨hε₁',hεs⟩ := lt_min_iff.mp hl
    obtain ⟨τ,hτ,κ₀,hκ₀,ξ₁,hξ₁,hpert⟩ := hε' ε hε hε₀'
    refine ⟨ε,⟨hε,hε₁'⟩,e,2*xStar e-ε,1/rho 2 e+ε,1/rho 2 e+ε,1/rho 2 e+ε,
      Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun κ₁ hκ₁ => ?_⟩
    have heb := five_sub_sqrt22_bounds.2
    have hρ : 0 < rho 2 e := by norm_num [rho,alpha]; linarith

    obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hκ₀ hκ₁)
    obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min hξ₁ (show 0 < κ/2 by positivity))
    have hxκ : 2 * ξ ≤ κ := by linarith [(lt_min_iff.mp hξ').2]
    obtain ⟨t,ht,ht'⟩ := exists_between (show theta 2 e < theta 2 e + τ by linarith)
    obtain ⟨⟨ht0,ht1,hlam,hfloor,_,hxξ⟩,γ,hγ,hpow⟩ :=
      hpert t κ ξ ht ht' hκ (lt_min_iff.mp hκ').1 hξ (lt_min_iff.mp hξ').1 hxκ
    obtain ⟨p,hp,hpd,hpt⟩ := choose_p hd hα ht ht0 ht1
    refine ⟨κ,⟨hκ,(lt_min_iff.mp hκ').2⟩,p,ξ,γ,hα,?_,?_,?_,?_,?_,?_,hlam,hfloor,hp,hpd,hξ,hxκ,hxξ,hγ,?_,?_,?_⟩
    all_goals try rw [hpt]
    all_goals try (intro h; omega)
    all_goals try exact fun c hc => ⟨(hpow c hc).1,(hpow c hc).2.2.2⟩
    all_goals try exact fun _ c hc => (hpow c hc).2.1
    · unfold xStar; linarith
    · linarith
    · positivity
    · exact le_rfl
    · exact le_rfl
    · rw [add_mul,div_mul_cancel₀ _ hρ.ne']; linarith [mul_pos hε hρ]
  · subst d
    have hα : 1+s ≤ alpha 3 0.402 := by linarith [range_d3 s hs]
    refine ⟨0,0,by norm_num,by norm_num,fun ε₁ hε₁ => ?_⟩
    obtain ⟨ε,hε,hε'⟩ := exists_between hε₁
    obtain ⟨τ,hτ,δ₁,hδ₁,κ₀,hκ₀,ξ₁,hξ₁,hpert⟩ := perturb_d3
    refine ⟨ε,⟨hε,hε'⟩,0.402,0.19598,0.38,0.703,0.915,
      Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩),fun κ₁ hκ₁ => ?_⟩

    obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hκ₀ hκ₁)
    obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min hξ₁ (show 0 < κ/2 by positivity))
    have hxκ : 2 * ξ ≤ κ := by linarith [(lt_min_iff.mp hξ').2]
    obtain ⟨t,ht,ht'⟩ := exists_between (show theta 3 0.402 < theta 3 0.402 + τ by linarith)
    obtain ⟨δ,hδ,hδ'⟩ := exists_between hδ₁
    obtain ⟨⟨ht0,ht1,hlam,hfloor,hxξ,_⟩,γ,hγ,hpow,hbase,_⟩ :=
      hpert t δ κ ξ ht ht' hδ hδ' hκ (lt_min_iff.mp hκ').1 hξ (lt_min_iff.mp hξ').1 hxκ
    obtain ⟨p,hp,hpd,hpt⟩ := choose_p hd hα ht ht0 ht1
    refine ⟨κ,⟨hκ,(lt_min_iff.mp hκ').2⟩,p,ξ,γ,hα,?_,?_,?_,?_,?_,?_,hlam,hfloor,hp,hpd,hξ,hxκ,hxξ,hγ,?_,?_,?_⟩
    all_goals try rw [hpt]
    all_goals try exact hpow
    all_goals try (intro h; omega)
    all_goals norm_num [xStar,rho,alpha]
  · subst d
    have hα : 1+s ≤ alpha 4 0.455 := by linarith [range_d4 s hs]
    refine ⟨0,0,by norm_num,by norm_num,fun ε₁ hε₁ => ?_⟩
    obtain ⟨ε,hε,hε'⟩ := exists_between hε₁
    obtain ⟨τ,hτ,δ₁,hδ₁,κ₀,hκ₀,ξ₁,hξ₁,hpert⟩ := perturb_d4
    refine ⟨ε,⟨hε,hε'⟩,0.455,0.08998,0.338,0.58,0.65,
      Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)),fun κ₁ hκ₁ => ?_⟩

    obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hκ₀ hκ₁)
    obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min hξ₁ (show 0 < κ/2 by positivity))
    have hxκ : 2 * ξ ≤ κ := by linarith [(lt_min_iff.mp hξ').2]
    obtain ⟨t,ht,ht'⟩ := exists_between (show theta 4 0.455 < theta 4 0.455 + τ by linarith)
    obtain ⟨δ,hδ,hδ'⟩ := exists_between hδ₁
    obtain ⟨⟨ht0,ht1,hlam,hfloor,hxξ,_⟩,γ,hγ,hpow,hbase,_⟩ :=
      hpert t δ κ ξ ht ht' hδ hδ' hκ (lt_min_iff.mp hκ').1 hξ (lt_min_iff.mp hξ').1 hxκ
    obtain ⟨p,hp,hpd,hpt⟩ := choose_p hd hα ht ht0 ht1
    refine ⟨κ,⟨hκ,(lt_min_iff.mp hκ').2⟩,p,ξ,γ,hα,?_,?_,?_,?_,?_,?_,hlam,hfloor,hp,hpd,hξ,hxκ,hxξ,hγ,?_,?_,?_⟩
    all_goals try rw [hpt]
    all_goals try exact hpow
    all_goals try (intro h; omega)
    all_goals norm_num [xStar,rho,alpha]
  · rcases eq_or_lt_of_le h₅ with h5|h6
    · subst d
      obtain ⟨x₀,hx₀,h5⟩ := perturb_d5
      obtain ⟨x,hx,hx',heα⟩ := range_dge5 5 s hs (min x₀ θ₁) (lt_min hx₀ hθ₁)
      have hα : 1+s ≤ alpha 5 (1/2-x) := by linarith
      have hsx : s ≤ ((5:ℕ):ℝ) / 2 - 1/2 - x := by unfold alpha at heα; linarith
      refine ⟨0,x,by norm_num,fun _ => ⟨hx,(lt_min_iff.mp hx').2,by linarith⟩,fun ε₁ hε₁ => ?_⟩
      obtain ⟨ε,hε,hε'⟩ := exists_between hε₁
      obtain ⟨τ,hτ,δ₁,hδ₁,κ₀,hκ₀,ξ₁,hξ₁,hpert⟩ := h5 x hx (lt_min_iff.mp hx').1
      refine ⟨ε,⟨hε,hε'⟩,1/2-x,x,1/3,1/2,1/2,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))),fun κ₁ hκ₁ => ?_⟩

      obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hκ₀ hκ₁)
      obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min hξ₁ (show 0 < κ/2 by positivity))
      have hxκ : 2 * ξ ≤ κ := by linarith [(lt_min_iff.mp hξ').2]
      obtain ⟨t,ht,ht'⟩ := exists_between (show theta 5 (1/2-x) < theta 5 (1/2-x) + τ by linarith)
      obtain ⟨δ,hδ,hδ'⟩ := exists_between hδ₁
      obtain ⟨⟨ht0,ht1,hlam,hfloor,hxξ,_⟩,γ,hγ,hpow,hbase,_⟩ :=
        hpert t δ κ ξ ht ht' hδ hδ' hκ (lt_min_iff.mp hκ').1 hξ (lt_min_iff.mp hξ').1 hxκ
      obtain ⟨p,hp,hpd,hpt⟩ := choose_p hd hα ht ht0 ht1
      refine ⟨κ,⟨hκ,(lt_min_iff.mp hκ').2⟩,p,ξ,γ,hα,?_,?_,?_,?_,?_,?_,hlam,hfloor,hp,hpd,hξ,hxκ,hxξ,hγ,?_,?_,?_⟩
      all_goals try rw [hpt]
      all_goals try exact hpow
      all_goals try (intro h; omega)
      all_goals norm_num [xStar,rho,alpha]
      all_goals linarith
    · obtain ⟨x₀,hx₀,h6'⟩ := perturb_dge6 d h6
      obtain ⟨x,hx,hx',heα⟩ := range_dge5 d s hs (min x₀ θ₁) (lt_min hx₀ hθ₁)
      have hα : 1+s ≤ alpha d (1/2-x) := by linarith
      have hsx : s ≤ ((d:ℝ)-1) / 2 - x := by unfold alpha at heα; linarith
      refine ⟨0,x,by omega,fun _ => ⟨hx,(lt_min_iff.mp hx').2,hsx⟩,fun ε₁ hε₁ => ?_⟩
      obtain ⟨ε₀,hε₀,hε'⟩ := h6' x hx (lt_min_iff.mp hx').1
      obtain ⟨ε,hε,hεlim⟩ := exists_between (lt_min hε₀ hε₁)
      obtain ⟨τ,hτ,κ₀,hκ₀,ξ₁,hξ₁,hpert⟩ := hε' ε hε (lt_min_iff.mp hεlim).1
      refine ⟨ε,⟨hε,(lt_min_iff.mp hεlim).2⟩,1/2-x,x,1/rho d (1/2-x)+ε,1/rho d (1/2-x)+ε,1/rho d (1/2-x)+ε,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨h6,rfl,rfl,rfl,rfl,rfl⟩))),fun κ₁ hκ₁ => ?_⟩
      have hd6 : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d from h6)
      have hρ : 0 < rho d (1/2-x) := by unfold rho alpha; linarith

      obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hκ₀ hκ₁)
      obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min hξ₁ (show 0 < κ/2 by positivity))
      have hxκ : 2 * ξ ≤ κ := by linarith [(lt_min_iff.mp hξ').2]
      obtain ⟨t,ht,ht'⟩ := exists_between (show theta d (1/2-x) < theta d (1/2-x) + τ by linarith)
      obtain ⟨⟨ht0,ht1,hlam,hfloor,hxξ⟩,γ,hγ,hpow⟩ :=
        hpert t κ ξ ht ht' hκ (lt_min_iff.mp hκ').1 hξ (lt_min_iff.mp hξ').1 hxκ
      obtain ⟨p,hp,hpd,hpt⟩ := choose_p hd hα ht ht0 ht1
      refine ⟨κ,⟨hκ,(lt_min_iff.mp hκ').2⟩,p,ξ,γ,hα,?_,?_,?_,?_,?_,?_,hlam,hfloor,hp,hpd,hξ,hxκ,hxξ,hγ,?_,?_,?_⟩
      all_goals try rw [hpt]
      all_goals try (intro h; omega)
      all_goals try exact fun c hc => ⟨(hpow c hc).1,(hpow c hc).2.2⟩
      all_goals try exact fun _ c hc => (hpow c hc).2.1
      · exact hx
      · unfold xStar; linarith
      · positivity
      · exact le_rfl
      · exact le_rfl
      · rw [add_mul,div_mul_cancel₀ _ hρ.ne']; linarith [mul_pos hε hρ]

#print axioms choose_powers
end KineticRiesz.Pro.MainC
