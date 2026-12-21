module
public import KineticRiesz.Pro.CorEqualForce
public import KineticRiesz.Impl.LaneA.ThClassStabNum
public import KineticRiesz.Impl.LaneA.ThClassStabRun
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassSubmult
open scoped ENNReal

abbrev count (β : ℝ) (q n : ℕ) := n * ⌈(n:ℝ)^β⌉₊ ^ q
abbrev exactAcc {d q n : ℕ} (s : ℝ) (hq : 2*q ≤ d) (β : ℝ)
    (X : Fin n → Pos d) := accR s hq (count β q n) (side β n q) ∅ X

theorem ceil_window {β : ℝ} {n : ℕ} (hβ : 0 ≤ β) (hn : 1 ≤ n) :
    (n:ℝ)^β / 2 ≤ (⌈(n:ℝ)^β⌉₊:ℕ) ∧
      (⌈(n:ℝ)^β⌉₊:ℕ) ≤ 2*(n:ℝ)^β := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n:ℝ)^β := Real.one_le_rpow hn' hβ
  have h := Nat.le_ceil ((n:ℝ)^β)
  have h' : (⌈(n : ℝ)^β⌉₊ : ℝ) < (n : ℝ)^β + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) β)
  constructor <;> linarith

/-- Only the actual unstable initial noise is used. The auxiliary scalar from
the older lemma is discarded by monotonicity, not evaluated at the grid power. -/
theorem homogeneous_numerics {R θ A T Cf Cd δ γ : ℝ}
    (hR : 0 < R) (hRθ : R < θ) (hT : 0 < T) (hCf : 0 ≤ Cf)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hA2 : 0 < A+2) (hδ : 0 < δ)
    (hCd : 0 ≤ Cd) :
    ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ n^(-γ) ≤ 1 ∧ (Cf+2)*n^(-γ)*T ≤ 1 ∧
      (3*n^(1+R)*Real.exp (-(n^θ))) *
          Real.exp (T*(n^R+(Cf+2)*n^(-γ))+Cf*(n^R)⁻¹*n^(2*R)) <
        n^(-γ)*n^(-A-2) ∧
      (3*n^(1+R)*Real.exp (-(n^θ))) *
          Real.exp (T*(n^R+(Cf+2)*n^(-γ))+Cf*(n^R)⁻¹*n^(2*R)) ≤
        Real.exp (-(n^θ)/2) ∧
      4*Real.exp (-(n^θ)/2) ≤ n^(-A) ∧ Cd*n^(-A-2) ≤ δ/Real.pi := by
  have h := tc19_numerics_ev (β := θ+1) (A' := 0) (A := A) (cf := 1)
    hR hRθ (by linarith) (by norm_num) hT hCf hγ0 hγ1 hA2 hδ hCd
  filter_upwards [h] with n hn
  obtain ⟨hn1,he,hr,hB,hE,h4,hD⟩ := hn
  have haux : 0 ≤ Real.exp (-(1 * n^(θ+1-0))) * T := by positivity
  have hs :
      (3*n^(1+R)*Real.exp (-(n^θ))) *
          Real.exp (T*(n^R+(Cf+2)*n^(-γ))+Cf*(n^R)⁻¹*n^(2*R)) ≤
      (3*n^(1+R)*Real.exp (-(n^θ)) + Real.exp (-(1*n^(θ+1-0)))*T) *
          Real.exp (T*(n^R+(Cf+2)*n^(-γ))+Cf*(n^R)⁻¹*n^(2*R)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right haux) (Real.exp_pos _).le
  exact ⟨hn1,he,hr,hs.trans_lt hB,hs.trans hE,h4,hD⟩

theorem homogeneous_force_scale {A β c ε D : ℝ} (hAβ : A < β) (hA2 : 0 < A+2)
    (hc : 0 < c) (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ c*(⌈(n:ℝ)^β⌉₊:ℕ)*(n:ℝ)^(-A) ∧
      (n:ℝ)^(-A-2) ≤ ε ∧ D*(n:ℝ)^(-A-2) ≤ (n:ℝ)^(-A) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hβA : 0 < β-A := sub_pos.mpr hAβ
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / c ≤ (n : ℝ) ^ (β - A) :=
    ((tendsto_rpow_atTop hβA).comp hcast).eventually_ge_atTop (1 / c)
  have hsmall := (hcast.eventually (rpow_neg_le_ev hA2 hε))
  have hsmall2 := (hcast.eventually (rpow_neg_le_ev (show 0 < (2:ℝ) by norm_num) (one_div_pos.2 hD)))
  filter_upwards [eventually_gt_atTop 0,hlarge,hsmall,hsmall2] with n hn hb he hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hc] at hb
  rw [le_div_iff₀ hD] at hd
  refine ⟨?_,by simpa only [neg_add_rev,sub_eq_add_neg,add_comm] using he,?_⟩
  · calc
      1 ≤ (n:ℝ)^(β-A)*c := hb
      _ = c*(n:ℝ)^β*(n:ℝ)^(-A) := by
        rw [sub_eq_add_neg,Real.rpow_add hn']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le) (Real.rpow_nonneg hn'.le _)
  · rw [show -A-2 = -2 + -A by ring,Real.rpow_add hn',←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hd)
      (Real.rpow_nonneg hn'.le (-A))).trans_eq (one_mul _)

variable {d q : ℕ} {hq : 2*q ≤ d} {s β A R θ T : ℝ}

theorem exact_grid_stability (hq0 : 0 < q) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hβ : 0 < β) (hβe : β * max (s-q) 0 < 1)
    (hAβ : A < β) (hA2 : 0 < A+2) (hR : 0 < R) (hRθ : R < θ)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (Y : ℝ → Fin n → Phase d),
      (∀ i t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => Y u i)
        ((Y t i).2,exactAcc s hq β (fun j => (Y t j).1) i) (Icc 0 T) t) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ i, (Y t i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (Y t i).1) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ i j, i ≠ j →
        (n:ℝ)^(-A) < gridDist q hq (Y t i).1 (Y t j).1) →
      (∫ t in (0:ℝ)..T, (1 + ⨆ i, (n:ℝ)⁻¹*∑ j ∈ Finset.univ.erase i,
        gridDist q hq (Y t i).1 (Y t j).1 ^ (-(((d-q:ℕ):ℝ)/2+orbitExcess d q s)-1))) ≤
          (n:ℝ)^(2*R) →
      ∀ ξ : DataSp d q n (side β n q), Y 0 = ξ.1 → NoiseOK θ ξ.2.1 ξ.2.2 →
      ∃ Z : ℝ → (Σ i, GridIdx (side β n q i)) → Phase d,
        Z 0 = arrayMap hq ξ ∧
        (∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt Z (arrField s (count β q n) (Z t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc (0:ℝ) T,
          (∀ b, ‖Z t b - phaseRotation q hq (gridAngle b.2) (Y t b.1)‖ ≤
            Real.exp (-((n:ℝ)^θ)/2)) ∧
          (∀ b b' : Σ i, GridIdx (side β n q i), b.1 ≠ b'.1 →
            gridDist q hq (Y t b.1).1 (Y t b'.1).1/2 ≤ ‖(Z t b).1-(Z t b').1‖) ∧
          (∀ (i : Fin n) (g a : GridIdx (side β n q i)), (∃ l, (a l).val ≠ 0) →
            δ/Real.pi * ‖fun l => 2*Real.pi*(shortRep (a l):ℝ)/(side β n q i l:ℝ)‖ ≤
              ‖(Z t ⟨i,g⟩).1-(Z t ⟨i,g+a⟩).1‖) := by
  obtain ⟨C,c,ε₀,D,hC,hc,hε₀,hD,hF⟩ := equal_forcebound hq hq0 s hs0 hs hp K hK δ hδ
  obtain ⟨Cd,hCd0,hCd⟩ := exists_within_lower hq hq0
  let e := max (s-q) 0
  let γ := (1-β*e)/4
  have he : 0 ≤ e := le_max_right _ _
  have hγ0 : 0 < γ := by dsimp [γ,e]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; nlinarith [mul_nonneg hβ.le he]
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),homogeneous_force_scale hAβ hA2 hc hε₀ hD,
    hcast.eventually (homogeneous_numerics hR hRθ hT hC.le hγ0 hγ1 hA2 hδ hCd0.le),
    hcast.eventually (eps2_le_ev hβ he hβe)] with n hn hsN hnum heps
  intro Y hY hYk hYs hInt ξ h0 hnoise
  obtain ⟨hmn,hεn,hDn⟩ := hsN
  obtain ⟨hn1,hγle,hρ,hB,hE,h4,hCdN⟩ := hnum
  let m := ⌈(n:ℝ)^β⌉₊
  have hm : 0 < m := side_pos (β:=β) (n:=n) (q:=q) hn
    ⟨0,hn⟩ ⟨0,hq0⟩
  have hmwin := ceil_window hβ.le hn
  have hεle := (heps m hmwin.1 hmwin.2).2
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let a : ℝ := ((d-q:ℕ):ℝ)/2+orbitExcess d q s
  let Λ : ℝ → ℝ := fun t => 1 + ⨆ i, (n:ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
    gridDist q hq (Y t i).1 (Y t j).1 ^ (-a-1)
  have hYc : ∀ i, ContinuousOn (fun t => Y t i) (Icc 0 T) :=
    fun i t ht => (hY i t ht).continuousWithinAt
  have hnA : 0 < (n:ℝ)^(-A) := Real.rpow_pos_of_pos hn0 _
  have hA0 : 3*(n:ℝ)^R*n*Real.exp (-(n:ℝ)^θ) ≤
      3*(n:ℝ)^(1+R)*Real.exp (-((n:ℝ)^θ)) := by
    rw [Real.rpow_add hn0,Real.rpow_one]
    exact le_of_eq (by ring)
  have hFB : ∀ t ∈ Icc (0:ℝ) T, ∀ y : (i : Fin n) → GridIdx (side β n q i) → Pos d,
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∑ i, anorm ρ 1 (y i) ≤ (n:ℝ)^(-A-2) →
      ∑ i, anorm ρ 0 (wdotA s hq (count β q n) (side β n q) ∅ (fun j => (Y t j).1) y i) ≤
          C*Λ t*(∑ i,anorm ρ 0 (y i)) +
            C*((n:ℝ)^(-γ))^2*(∑ i,anorm ρ 2 (y i)) + 0 := by
    intro t ht y ρ hρ0 hρ1 hthr
    have hb := hF hn hm (fun j => (Y t j).1) (hYk t ht) y ρ hρ0 hρ1 _ hnA
      (fun i j hij => (hYs t ht i j hij).le) hmn (hthr.trans hεn)
      ((mul_le_mul_of_nonneg_left hthr hD.le).trans hDn)
    have hform : ∑ i, anorm ρ 0 (wdotA s hq (count β q n) (side β n q) ∅ (fun j => (Y t j).1) y i) ≤
          C*Λ t*(∑ i,anorm ρ 0 (y i)) +
            C*((1+Real.log m)*(m:ℝ)^max (s-q) 0/n)*(∑ i,anorm ρ 2 (y i)) := by
      unfold wdotA accR
      unfold side at y ⊢
      simpa only [Finset.notMem_empty,and_self,not_false_eq_true,ite_true,count,m,Λ,a] using hb
    rw [add_zero]
    have hyn : 0 ≤ ∑ i, anorm ρ 2 (y i) :=
      Finset.sum_nonneg fun i _ => anorm_nonneg ρ 2 (y i)
    exact hform.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεle hC.le) hyn) _)
  have hRun := tc19_fixed hq (side_pos (β:=β) hn) s (count β q n) ∅ Y Λ ξ.2
    (nR := (n:ℝ)^R) (ε := (n:ℝ)^(-γ)) (C := C) (C₀ := C+2) (η := 0)
    (thr := (n:ℝ)^(-A-2)) (A0b := 3*(n:ℝ)^(1+R)*Real.exp (-((n:ℝ)^θ)))
    (L := (n:ℝ)^(2*R)) (E2 := Real.exp (-((n:ℝ)^θ)/2)) (nA := (n:ℝ)^(-A))
    (δ := δ) (Cd := Cd) hT.le hY (fun t ht i l => (hYk t ht i).2 l) hYs
    (continuousOn_Lam hq Y hYc hnA hYs)
    (fun t ht => Lam_nonneg hq (Y t) hn0.le hnA (hYs t ht))
    hInt hFB hnoise (Real.one_le_rpow hn1 hR.le) (Real.rpow_pos_of_pos hn0 _) hγle
    hC.le (by linarith) (by linarith) (by norm_num) hρ hA0
    (by simpa only [zero_mul,add_zero] using hB)
    (by simpa only [zero_mul,add_zero] using hE)
    h4 hnA hδ hCd0.le hCd hCdN
  obtain ⟨⟨Z,hZ⟩,hZ'⟩ := hRun
  refine ⟨Z,?_,hZ.2,hZ' Z hZ⟩
  rw [hZ.1,h0]

end KineticRiesz.Pro.EqualGrid
