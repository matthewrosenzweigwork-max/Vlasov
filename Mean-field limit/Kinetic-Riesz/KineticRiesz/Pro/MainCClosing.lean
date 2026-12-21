module
public import KineticRiesz.Pro.MainCReduction
public import KineticRiesz.Pro.MainCSecondTime
public import KineticRiesz.Pro.MainCMidSlab
public import KineticRiesz.Pro.MainCMidTotal
public import KineticRiesz.Pro.MainCCanonRemSum
public import KineticRiesz.Pro.MainCEqualDrop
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



theorem corrected_clipping (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :

    ∀ θbar > 0, ∃ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θbar < e₂ ∧ e₂ < 5 - Real.sqrt 22) ∧
      (5 ≤ d → 0 < xs ∧ xs < min θbar (1/4) ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) ∧
    ∀ εbar > 0, ∃ ε ∈ Ioo (0:ℝ) εbar, ∃ e a c₀ c₁ c₂ : ℝ,
      IsTableRow d e₂ xs ε e a c₀ c₁ c₂ ∧
    ∀ κbar > 0, ∃ κ ∈ Ioo (0:ℝ) κbar,
    ∀ ξbar > 0, ∃ p ξ γ : ℝ, ξ < ξbar ∧ AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ ∧
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∃ Nmin : ℕ, ∀ N₀ ≥ Nmin,

    ∃ Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let sourceScale := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let F := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (sourceScale N n) δ (alpha d e)
      (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Z

    let W := activeCanon K χ ψ e c₀ c₁ κ a h₀ f (aAt a₀ Z) T Q i N₀
    let H := fun (N n : ℕ) => (N:ℝ)^(-shiftQ d xs c₀ c₁ (c N n))
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n)
      (inRange1 N c₀ (r n)) (Q N n)
    let P := fun N n => project (fun t => densMeas (f t)) (U N n)
    let Y := fun (N n : ℕ) => Mid.Y (N := N) K χ ψ (r i) (sourceScale N n) δ (H N n)
      (alpha d e) (r n) (b N n) f a₀ Z (h n)
    let S := fun N n => if n ∈ kept i N₀ N c₀ then pairStatistic (N := N) (P N n)
      else pairStatistic (P N n) + Y N n
    let S' := fun N n => if n ∈ kept i N₀ N c₁ then S N n else F N n
    let D := fun N => kept i N₀ N c₂

    let R := fun n => (r n) ^ (0.46:ℝ)
    let E := fun N n => Equal.principal K χ (R n) f (U N n)
    let Df := fun N n => Equal.defect K χ (R n) f (U N n)
    let η := fun N n t => Equal.scalar N (densMeas (f t)) (E N n t) +
      Equal.scalar N (densMeas (f t)) (Df N n t)
    shiftBounds K χ ψ f a₀ T Z xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ ∧
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) ∧
      ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      let Qm := fun N => corrected f (D N) (amplitude ξ m) (S' N)
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
        (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
        Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
          Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) +
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀,
        clipLoss (amplitude ξ m n) (scaleForce K χ f (W N) (η N) n t z)
          (pairStatistic (N:=N) (P N n) (t,z) + Y N n (t,z)) ∂prodLaw (f t) N) atTop := by
  intro θbar hθbar
  obtain ⟨e₂,xs,h₂,h₅,hε⟩ :=
    corrected_reduction hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ θbar hθbar
  refine ⟨e₂,xs,h₂,h₅,?_⟩
  intro εbar hεbar
  obtain ⟨ε,hε',e,a,c₀,c₁,c₂,hrow,hκ⟩ := hε εbar hεbar
  refine ⟨ε,hε',e,a,c₀,c₁,c₂,hrow,?_⟩
  intro κbar hκbar
  obtain ⟨κ,hκ',hξ⟩ := hκ κbar hκbar
  refine ⟨κ,hκ',?_⟩
  intro ξbar hξbar
  obtain ⟨p,ξ,γ,hξ',hp,C,Cp,δ₁,hδ₁,hδ⟩ := hξ ξbar hξbar
  obtain ⟨δM,hδM,hMid⟩ := Mid.material_sum hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ
    (fun hd5 => ⟨(h₅ hd5).1, (lt_min_iff.mp (h₅ hd5).2.1).2, (h₅ hd5).2.2⟩) hrow
  obtain ⟨_,_,_,_,_,_,hgap⟩ := same_margin hd hs hp
  obtain ⟨Hp,hHp,hproj⟩ := projection_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hrow hp.toFirstPowers hgap
  obtain ⟨Hd,hHd,hdp⟩ := Equal.defect_drop hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ'.1.le
  refine ⟨p,ξ,γ,hξ',hp,C,Cp,min δ₁ δM,lt_min hδ₁ hδM,?_⟩
  intro δ hδ'
  obtain ⟨hh₁,hh₂⟩ := lt_min_iff.mp hδ'.2
  obtain ⟨hbar,hbar',hh⟩ := hδ δ ⟨hδ'.1,hh₁⟩
  refine ⟨min (min hbar 1) (min Hp Hd),lt_min (lt_min hbar' one_pos) (lt_min hHp hHd),?_⟩
  intro h₀ hh₀
  obtain ⟨hh',hh1'⟩ := le_min_iff.mp (le_min_iff.mp hh₀.2).1
  obtain ⟨hHp',hHd'⟩ := le_min_iff.mp (le_min_iff.mp hh₀.2).2
  obtain ⟨I,hI⟩ := hh h₀ ⟨hh₀.1,hh'⟩
  refine ⟨max I 1,?_⟩
  intro i hi
  have hi2 : (2:ℝ)^(-(i:ℝ)) ≤ 1/2 :=
    ((dyadic_le_iff i 1).mpr (max_le_iff.mp hi).2).trans (by norm_num [Real.rpow_neg])
  obtain ⟨Nmin,hNmin⟩ := hI i (max_le_iff.mp hi).1
  refine ⟨Nmin,?_⟩
  intro N₀ hN₀
  obtain ⟨Q,M,hM,μ,hshift,hW,_,_,_,A,B',hA,hB,hest⟩ := hNmin N₀ hN₀
  refine ⟨Q,?_⟩
  intro r c sourceScale F W H b l h U P Y S S' D R E Df η
  refine ⟨hshift,hW,A,B',hA,hB,?_⟩
  intro m hm
  obtain ⟨h₁,h₂',h₃,h₄⟩ := hest m hm
  refine ⟨h₁,h₂',h₃,h₄.trans (add_le_add le_rfl ?_)⟩
  let L := fun N => kept i N₀ N c₁ \ kept i N₀ N c₀
  let G := fun (N n : ℕ) t => tripleStatistic (N:=N) (remainder (densMeas (f t)) (MainC.H K f (P N n) t))
  let Tm := fun (N n : ℕ) => midR (N:=N) K χ ψ (r n) (b N n) (h n) f a₀ Z
  let V := fun N n t (z : Config d N) => clipLoss (amplitude ξ m n)
    (scaleForce K χ f (W N) (η N) n t z) (pairStatistic (N:=N) (P N n) (t,z) + Y N n (t,z))
  let cost := fun N (U : ℝ → Config d N → ℝ≥0∞) =>
    ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N
  let rem := fun N t z => ∑ n ∈ L N,
    (‖G N n t z + material K (Y N n) t z‖ₑ + V N n t z)
  refine (hdp h₀ ⟨hh₀.1,hHd'⟩ i N₀ C Cp Q hW rem).trans ?_
  have hP := hproj h₀ ⟨hh₀.1,hHp'⟩ i N₀ C Cp Q hW
  have hY := hMid δ ⟨hδ'.1,hh₂⟩ h₀ ⟨hh₀.1,hh1'⟩ i hi2 hκ'.1 hp N₀ hshift
  let loss := fun N => cost N (fun t z => ∑ n ∈ L N, V N n t z)
  let mat := fun N => cost N (fun t z => ∑ n ∈ L N, ‖material K (Y N n) t z + Tm N n t z‖ₑ)
  refine (limsup_drop_zero (B := fun N => mat N + loss N) hP ?_).trans
    (limsup_drop_zero (A := mat) (B := loss) hY (Eventually.of_forall fun N => le_rfl))
  refine Eventually.of_forall fun N => second_time hK2 hf₀ hsol (L N) (G N) (Tm N) (Y N) (V N) ?_ ?_
  · exact fun n _ => triple_slab hd hK2 hs hKb hr hw hf₀ hsol hZ (P N n) N
  · intro n hn
    have hb := hW N n (Finset.mem_sdiff.mp hn).1
    exact Mid.midR_slab hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ
      hb.hr ⟨hb.hl.trans_le hb.hlb,hb.hb1⟩ hb.hh N

#print axioms corrected_clipping
end KineticRiesz.Pro.MainC
