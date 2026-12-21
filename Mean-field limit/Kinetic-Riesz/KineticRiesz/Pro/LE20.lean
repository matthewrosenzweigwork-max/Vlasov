module

public import KineticRiesz.Pro.LE20Transfer
public import KineticRiesz.Pro.LE20Budget
public import KineticRiesz.Impl.LaneP.LemEst.LE10g
public import KineticRiesz.Impl.LaneF.DyadicMeans
public import KineticRiesz.Impl.LaneA.LemEstAssembly

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

open KineticRiesz.Impl.LaneT.LemEst

open Classical in
/-- Same-pair integral at each scale (eq:same, LE-20). -/
theorem le20 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) := by
  intro Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H₀, b₁, hb₁, hpt⟩ := le20_pt_of_17b d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT
    (compFlow_vel_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT)
    (compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT)
    Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₁, hK, hδ, hKζ, _, hN⟩ :=
    KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT
      Tst hTT hTst ζ hζ
  obtain ⟨W, N₂, hW⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨Rr, hRr, hr⟩ := exists_radius_bound q hq hK
  let R0 := max Rb 0
  let M := max Mb 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨r₀, hr₀, C14, hC14, N₃, hvel⟩ := compFlow_vel_grid d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT
    Tst hTT hTst ζ hζ δ R0 Rr hδ hR0 hRr
  let p : ℝ := ((d-q : ℕ) : ℝ)
  let a := p/2 + orbitExcess d q s
  have hp2 : 2 ≤ p := by unfold p; exact_mod_cast hp
  have he0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  have ha1 : 1 ≤ a := by unfold a; linarith
  have ha0 := zero_le_one.trans ha1
  have hap : a < p := by unfold a; linarith
  obtain ⟨Ck, hCk, hck⟩ := le20_kernel q hq hp hs0 hK hδ (R := R0) (W := W)
    (fun x hx => (hKζ _ hx).2) hap hM
  obtain ⟨b₀, hb₀, hb₀₁, hbudget⟩ := le20_budget hR0 hTT hr₀ hb₁
  refine ⟨H₀, b₀, hb₀, ?_⟩
  intro H hH bst hbst hbst₀ φ φfar hφ
  obtain ⟨Cg, hCg, N₄, hgrad⟩ := hpt H hH bst hbst (hbst₀.trans hb₀₁) φ φfar hφ
  have hA : 0 ≤ le20A d q Rr := by unfold le20A; positivity
  have hθ := le20Theta_nonneg hap
  have hV : 0 ≤ le20Vol d R0 := ENNReal.toReal_nonneg
  have hv : 0 ≤ le20VelVol d R0 := ENNReal.toReal_nonneg
  have hQ : 0 ≤ le20Q0 d q R0 Rr a := by unfold le20Q0; positivity
  have hc : 0 ≤ c := (bump_c_pos hbump).le
  have hC : 0 ≤ le20Cg c M Ck Cg := by unfold le20Cg; positivity
  refine ⟨le20TimeConst p a R0 (le20Cg c M Ck Cg) (le20Vol d R0) C14 (le20A d q Rr)
      (le20Theta a p) (le20Q0 d q R0 Rr a), max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN0 Ψ hΨ i j hij t ht k
  obtain ⟨⟨hn₁, hn₂⟩, hn₃₄⟩ := (show (N₁ ≤ N ∧ N₂ ≤ N) ∧ max N₃ N₄ ≤ N from
    ⟨max_le_iff.mp (max_le_iff.mp hN0).1, (max_le_iff.mp hN0).2⟩)
  obtain ⟨hn₃, hn₄⟩ := max_le_iff.mp hn₃₄
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  let b := bst / 2 ^ k
  have hb : 0 < b := by unfold b; positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  obtain ⟨hbh, hbr, hbt, hρ⟩ := hbudget b hb (hbbst.trans hbst₀)
  have htb := (add_le_add_left ht.2 (Real.sqrt b)).trans hbt
  have hS : ∀ l, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ z, compDens f₀ Ψ l τ z ≠ 0 → z.1 ∈ K ∧ ‖z‖ ≤ R0 := by
    intro l τ hτ z hz
    obtain ⟨h1,h2⟩ := ((hN N hn₁ Ψ hΨ l).1 τ hτ).1 z hz
    exact ⟨h1, h2.trans (le_max_left _ _)⟩
  have hM' : ∀ l z, compDens f₀ Ψ l t z ≤ M :=
    fun l z => (((hN N hn₁ Ψ hΨ l).1 t htT).2.1 z).trans (le_max_left _ _)
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hm := fun l => (hreg l t htT).1.continuous.measurable
  have hD := le20_ae q hq hp (hm i) (hm j) hRr
    (fun z hz => hr _ (hS i t htT z hz.ne').1) hM (hM' j)
    (fun z hz => (norm_snd_le z).trans (hS j t htT z hz).2)
  have hker := hck f₀ N (side N) Ψ j t (hW N hn₂ j) (hm j)
    ((hN N hn₁ Ψ hΨ j).1 t htT).2.2.1 (hM' j) (hS j t htT)
  refine le_trans (le20_transfer hΨ hbump htT i j hM hCk hCg hb htb
    (fun z z' => ‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t z z'‖)
    (fun z z' => ‖gradL s hq f₀ h χ H φ N (side N) Ψ b i j t z z'‖) (fun _ _ => norm_nonneg _)
    (a := a) (p := p) (hM' i) (hM' j) hD
    (fun z z' hz hz' => hker z z' (hS i t htT z hz.ne').1 (hS j t htT z' hz'.ne').1)
    (hgrad N hn₄ Ψ hΨ i j hij t ht k)) ?_
  have hexp : (1/2:ℝ) - 2*orbitExcess d q s = 1/2 + p - 2*a := by unfold a; ring
  rw [hexp]
  refine le20_time volume _ _ (le20Weight_meas q hq a (hm i) (hm j)) (le20Hit_meas hΨ htT i j b)
    hb (hbh.trans (by norm_num)) ha1 hap.le hR0 hC hV hC14 hA hθ hQ hρ ?_ ?_
  · intro u hu
    have htu : t + u ≤ Tst := by linarith [hu.2]
    exact le20_hit hΨ htT i j hR0 hRr hC14 ha0 hap hb hu.1 htu (hρ u hu) hr hS
      (fun x hx => hvel N hn₃ Ψ hΨ i t htT u hu.1 (hu.2.trans hbr) htu b hb hbh x (hKζ x hx).2)
  · exact le20_mass q hq ha0 hap hRr (hm i) (fun z hz => (hS i t htT z hz.ne').2)
      (fun z hz => ⟨(hS j t htT z hz.ne').2, hr _ (hS j t htT z hz.ne').1⟩)

example : KineticRiesz.Impl.LaneA.LemEstAssembly.Le10gStmt := le10g
example : KineticRiesz.Impl.LaneA.LemEstAssembly.Le20Stmt := le20
#print axioms le10g
#print axioms le20

end

end KineticRiesz.Impl.LaneP.LemEst
