module

public import KineticRiesz.Pro.ClassSameRow
public import KineticRiesz.Pro.ClassForceSingle
public import KineticRiesz.Pro.ClassGradMask
public import KineticRiesz.Pro.ClassTC8

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Pro.Est Triple

theorem same_label (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
    ∀ S : Finset ℕ, ∀ t ∈ Icc (0 : ℝ) T,
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (D * (nG N:ℝ)^(-ξ)) ∧
      ∀ x, |diagonal (fun i j =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
          (gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t) (x i) (x j))
          (centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t (x i) (x j)))| ≤ D + E x := by
  obtain ⟨He,be,hbe,he⟩ := (KineticRiesz.Impl.LaneF.lem_est d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT).2 Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Kx,δ,V,M,_,_,Nt,hKx,hδ,hkr,_,hTC⟩ := KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W,Nw,hwGrid⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨J,hJ,hforce⟩ := single_force hs0 hq hp horb Kx hKx δ hδ V |M| W (abs_nonneg _)
  have hn : Tendsto nG atTop atTop := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · rw [show nG = id from funext (hgrid0 hq0)]
      exact tendsto_id
    · obtain ⟨hP,m,hG⟩ := hgrid hq0
      exact tendsto_grid hG hP.1 hP.2.2.2.1
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  have ha : 0 ≤ ((d-q:ℕ):ℝ)/2 + orbitExcess d q s :=
    add_nonneg (by positivity) (le_max_right _ _)
  have hp' : 0 < 1/2 - 2*orbitExcess d q s := by linarith
  obtain ⟨ξ,hξ,hb'⟩ := same_bound d (Phase d) ha hp'
  refine ⟨ξ,He,min ((Tst-T)^2) be,hξ,by positivity,?_⟩
  intro H hHe hH bst hbst hbb φ φfar hφ
  obtain ⟨hwin,hbe'⟩ := le_min_iff.mp hbb
  obtain ⟨C,Ne,hest⟩ := he H hHe bst hbst hbe' φ φfar hφ
  let D := max 1 C
  have hCD : C ≤ D := le_max_right _ _
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨B,hB,hb⟩ := hb' bst D J hbst hD hJ
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop Nt,eventually_ge_atTop Nw,eventually_ge_atTop Ne,
    hn.eventually hb] with N ht0 hw0 he0 hN
  intro Ψ hΨ S t ht
  let μ := fun i => densMeas (compDens f₀ Ψ i t)
  have hE := ((hest N he0).2 Ψ hΨ).2.2
  have hTC' := hTC N ht0 Ψ hΨ
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hg (i) : Continuous (fun x : ℝ × Phase d => h (Ψ i (clampT Tst x.1) 0 x.2)) :=
    clamp_hflow_of_D (ht'.1.trans ht'.2) i (fun u hu z => ⟨_, ((hTC' i).1 u hu).2.2.2.2.2.2 z⟩)
  have hdif := fun i u hu => ((hTC' i).1 u hu).2.2.2.2.1
  have hprob (i) : IsProbabilityMeasure (μ i) := ((hTC' i).1 t ht').2.2.1
  have hb (k : ℕ) : 0 < bst/2^k := by positivity
  have hsmall (k : ℕ) : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hw (k : ℕ) : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt (bst/2^k)) := by
    have hs' := Real.sqrt_le_iff.mpr ⟨hgap.le, (hsmall k).trans hwin⟩
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hd' : 1 ≤ d := by omega
  have hs' : s+1 < d := by linarith
  let K := fun j => centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t
  let L := fun (k : ℕ) i j => gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t
  have hker (j) := centered_data f₀ N (side N) Ψ t j (angAvgForce s q hq)
    (measurable_angAvgForce_joint s q hq)
  refine hN μ K (fun k i j => mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t) (L k i j)) S
    (fun j => (hker j).1) ?_ ?_ ?_ ?_
  · intro i j hij k
    obtain ⟨_,_,hreg⟩ := hΨ.regular
    have hu := (hE i j hij t ht k).1
    have hum := (avgU_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH.le (hb k)
      hφ.1.continuous hφ.2.1 (hw k)).1
    exact mask_meas (hreg i t ht').1.continuous.measurable (hreg j t ht').1.continuous.measurable
      hum (fun x y hx hy => (hu x y hx hy).2)
  · intro i j hij
    obtain ⟨_,_,hreg⟩ := hΨ.regular
    have hh (k) := (hTC' k).1 t ht'
    filter_upwards [ae_compDens_pos hΨ ht' i] with x hx
    have hk := ((hh i).1 x hx.ne').1
    refine hforce (nG N) N (side N) f₀ Ψ t j x (hreg j t ht').1.continuous.measurable (hprob j)
      (fun y => ((hh j).2.1 y).trans (le_abs_self _))
      (fun y hy => (norm_snd_le y).trans ((hh j).1 y hy).2) ?_
      (hwGrid N hw0 j) hk (hkr _ hk).2
    intro y hy
    exact ⟨((hh j).1 y hy).1,(hkr _ ((hh j).1 y hy).1).2⟩
  · intro i j hij k
    obtain ⟨_,_,_,_,_,hsame,_⟩ := hE i j hij t ht k
    refine le_trans ?_ (hsame.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCD (by positivity))))
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_compDens_pos hΨ ht' i),
      Measure.quasiMeasurePreserving_snd.ae (ae_compDens_pos hΨ ht' j)] with z hz hz'
    rw [mask_eq hz hz']
  · intro i j hij k x y
    by_cases hx : 0 < compDens f₀ Ψ i t x ∧ 0 < compDens f₀ Ψ j t y
    · rw [mask_eq hx.1 hx.2]
      obtain ⟨_,_,_,_,hl,_⟩ := hE i j hij t ht k
      exact (hl x y hx.1 hx.2).2.trans (mul_le_mul_of_nonneg_right
        (log_mono hD.le hCD _) (by positivity))
    · have hzero : mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t) (L k i j) x y = 0 :=
        Set.indicator_of_notMem (show (x,y) ∉ {p : Phase d × Phase d |
          0 < compDens f₀ Ψ i t p.1 ∧ 0 < compDens f₀ Ψ j t p.2} from hx) _
      rw [hzero,norm_zero]
      have hlog := Real.log_natCast_nonneg (nG N)
      positivity

#print axioms same_label

end KineticRiesz.Pro.Class
