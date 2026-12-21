module
public import KineticRiesz.Pro.ClassHeight
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Impl.LaneF.GridConv
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
public import KineticRiesz.Impl.LaneA.ThClassFbStep
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneA

def angleMass (q : ℕ) : ℝ := ((2 * Real.pi)^q)⁻¹ * volume.real (torusBox q)

theorem discrete_mean_norm {I : Type*} [Fintype I] {f : I → Pos d}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖(Fintype.card I : ℝ)⁻¹ • ∑ i, f i‖ ≤ B := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)]
  have h := (norm_sum_le Finset.univ f).trans (Finset.sum_le_sum (fun i _ => hf i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)).trans ?_
  rcases eq_or_ne (Fintype.card I : ℝ) 0 with he|he
  · simpa only [he,inv_zero,zero_mul] using hB
  · rw [inv_mul_cancel_left₀ he]

theorem mean_norm_le {S : Finset (Fin n)} {f : Fin n → Pos d} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∑ j, gridWeight N side j = 1) (hf : ∀ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑ i ∈ S, gridWeight N side i • f i‖ ≤ B := by
  have hs : ∑ i ∈ S, gridWeight N side i ≤ 1 := le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => ThClassFb.gridWeight_nonneg N side i)) hw.le
  have hb := mul_le_mul_of_nonneg_right hs hB
  rw [one_mul,Finset.sum_mul] at hb
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hb)
  intro i hi
  rw [norm_smul,Real.norm_of_nonneg (ThClassFb.gridWeight_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (ThClassFb.gridWeight_nonneg _ _ _)

theorem jr_norm {x y : Pos d} {ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hxy : ρ ≤ gridDist q hq x y) (S : Fin q → ℕ) :
    let B := max 1 (angleMass q) * ρ ^ (-(s+1))
    ‖(Fintype.card (GridIdx S) : ℝ)⁻¹ •
      ∑ α : GridIdx S, rieszForce s (x - planeRotation q hq (gridAngle α) y)‖ ≤ B ∧
    ‖angAvgForce s q hq x y‖ ≤ B := by
  have hK (α) : ‖rieszForce s (x-planeRotation q hq α y)‖ ≤ ρ ^ (-(s+1)) :=
    (norm_rieszForce_le _ _).trans (Real.rpow_le_rpow_of_nonpos hρ
      (hxy.trans (gridDist_le_dist_rot q hq x y α)) (by linarith))
  constructor
  · exact (discrete_mean_norm (by positivity) (fun α => hK (gridAngle α))).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hfin : volume (torusBox q) < ⊤ :=
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
    unfold angAvgForce
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2*Real.pi)^q)⁻¹)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (angleMass q)) (by positivity))
    unfold angleMass
    rw [mul_assoc,mul_comm (volume.real _)]
    exact mul_le_mul_of_nonneg_left
      (norm_setIntegral_le_of_norm_le_const hfin (fun α _ => hK α)) (by positivity)

theorem rep_diff_point (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) {t M V A : ℝ} (ht : t ∈ Icc (0:ℝ) Tst)
    (hR : ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ V)
    (hM : ∀ i z, compDens f₀ Ψ i t z ≤ M)
    (hw : ∑ j, gridWeight N side j = 1) (exc : Finset (Fin n)) (x : Config d n)
    (hζ : ∀ i, ζ (x i).1 = 1)
    (hsep : ∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1)
    (hn : 1 ≤ (n:ℝ)) (ha : 0 ≤ A)
    (hN : max 1 (angleMass q) + |M * fieldConst d s V| ≤ n) (i : Fin n) :
    ‖accR s hq N side exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (x i).1‖ ≤ (n:ℝ)^(A*(s+1)+1) := by
  have hn' := zero_lt_one.trans_le hn
  have hpow : ((n:ℝ)^(-A))^(-(s+1)) = (n:ℝ)^(A*(s+1)) := by
    rw [← Real.rpow_mul hn'.le,neg_mul_neg]
  have hgt : 1 ≤ (n:ℝ)^(A*(s+1)) := Real.one_le_rpow hn (by positivity)
  have href : ‖compField s f₀ (gridWeight N side) Ψ t (x i).1‖ ≤ |M * fieldConst d s V| := by
    obtain ⟨_,_,hreg⟩ := hΨ.regular
    refine mean_norm_le (abs_nonneg _) hw fun j _ => ?_
    refine (norm_densMeas_field_le hd hs hsd (f := compDens f₀ Ψ j t)
      (hreg j t ht).1.continuous.measurable ?_ (hR j) (x i).1).trans (le_abs_self _)
    intro y
    rw [abs_of_nonneg (show 0 ≤ compDens f₀ Ψ j t y from LaneA.bumpWith_nonneg hb _)]
    exact hM j y
  unfold accR refAcc
  rw [hζ,one_smul,add_sub_add_left_eq_sub,Real.rpow_add hn',Real.rpow_one,mul_comm _ (n:ℝ)]
  refine (norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hN (by positivity)))
  rw [add_mul]
  refine add_le_add (mean_norm_le (by positivity) hw ?_)
    (href.trans (le_mul_of_one_le_right (abs_nonneg _) hgt))
  intro j hj
  have hh := jr_norm hs (by positivity) (hsep i j (Finset.mem_erase.mp hj).1.symm).le (side j)
  dsimp only at hh
  rw [hpow] at hh
  split
  · exact hh.1
  · exact hh.2


variable {β η lam A A' A'' R θ : ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem rep_diff_ev (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hq0 : 0 < q) (hp : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hg : IsGridFamily q β η lam nG m sd) (hb : BumpWith q hq c₀ h f₀)
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ exc : Finset (Fin (nG N)), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Config d (nG N),
      (∀ i, 0 < compDens f₀ Ψ i t (x i)) →
      (∀ i j, i ≠ j → (nG N:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) →
      ∀ i, ‖accR s hq N (sd N) exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1‖ ≤ (nG N:ℝ)^(A*(s+1)+1) := by
  obtain ⟨K,δ,V,M,N₀,_,_,hK,hcomp⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs hsd hb hTst
    (hT.trans hTT) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd
    (fun _ => ⟨hp,m,hg⟩) (fun h => absurd h hq0.ne')
  have hs' : s+1 < (d:ℝ) := by linarith
  have hsum := LemEstCloseEv.gridWeight_sum_ev (side := sd) (fun _ => ⟨m,hg⟩) (fun h => absurd h hq0.ne')
  obtain ⟨hβ,-,-,hl,-,ha,ha',ha'',-⟩ := hp
  have hA := ha''.le.trans (ha'.trans ha.le)
  have hn := ThClassFbGrowth.tendsto_nG hg hβ hl
  filter_upwards [hsum, eventually_ge_atTop N₀, hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (max 1 (angleMass q) + |M * fieldConst d s V|))]
    with N hw hN hn₁ hn₂ Ψ hΨ exc t ht x hx hsep i
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT⟩
  have hf (j) := hcomp N hN Ψ hΨ j t ht'
  exact rep_diff_point (by omega) hs hs' hb hΨ ht'
    (fun j z hz => ((hf j).1 z hz).2) (fun j => (hf j).2) hw exc x
    (fun j => (hK _ ((hf j).1 _ (hx j).ne').1).1) hsep hn₁ hA hn₂ i

#print axioms rep_diff_ev
end KineticRiesz.Pro.Class
