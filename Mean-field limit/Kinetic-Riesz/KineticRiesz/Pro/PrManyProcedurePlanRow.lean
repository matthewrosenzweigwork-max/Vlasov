module
public import KineticRiesz.Pro.PrManyProcedurePlan

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {sd : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

theorem planned_size_energy (e : Fin N ≃ Vertex sd) (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hsd : s < (d:ℝ)-1) (hn : 0 < n) (hN : 0 < N)
    (hS : ∀ i j, 0 < sd i j) (hb : BumpWith q hq c h μ)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*jitScale n θ → |μ z-μ (z+v)| ≤ trimScale n/2)
    (hκ : 1/2 ≤ massKept μ (trimScale n))
    {R δ E W C K a b γ p : ℝ}
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hW : 0 ≤ W) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : 0 < a) (hb' : 0 < b) (hγ : 0 < γ) (hp : 1 ≤ p)
    (hab : a+b ≤ 1) (hvar : 2*a+2*b+γ ≤ 1) (htail : b+γ ≤ a*(p-1))
    (hγ1 : γ ≤ 1)
    (hkc : K = 2*volume.real (tsupport μ))
    (hMom : (∫⁻ z : Phase d × Phase d, ENNReal.ofReal
      (|rieszPotential s (z.1.1-z.2.1)|^p) ∂((densMeas μ).prod (densMeas μ))) ≤ ENNReal.ofReal C)
    (hMb : (R+1)^2/2 ≤ (n:ℝ)^a)
    (hRδ : ∀ z : Phase d, μ z ≠ 0 → ‖z‖ ≤ R ∧ ∀ j, δ ≤ planeRadius q hq j z.1)
    (hω : ∀ i, (n:ℝ)*gridWeight N sd i ≤ W)
    (hown : ∀ ξ : DataSp d q n sd, NoiseOK θ ξ.2.1 ξ.2.2 →
      (∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1) →
        ∀ i (a : GridIdx (sd i)), (N:ℝ)⁻¹ * ∑ b : GridIdx (sd i),
        rieszPotential (if s = 0 then 1/2 else s)
          ((arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1) ≤ E) :
    let D := 4*K+W/2+C/2+1
    let B := E+(W/(n:ℝ))*(2*(R+1))
    ∃ v : ProcedureRow hq μ θ N sd,
      v.e = e ∧ v.scale = (3*(D*(n:ℝ)^(-b))+B/2)⁻¹ ∧
      ((prodLaw μ n).prod (configMeas v.f)) (v.bad s) ≤
        ENNReal.ofReal ((1+64*W/D^2+2*C/D+K)*(n:ℝ)^(-γ)) := by
  let x : ℝ := n
  let D := 4*K+W/2+C/2+1
  let B := E+(W/x)*(2*(R+1))
  let κ := massKept μ (trimScale n)
  let t := jitScale n θ
  let eps := D*x^(-b)
  let M := x^a
  have hx : 1 ≤ x := by
    show (1:ℝ) ≤ (n:ℝ); exact_mod_cast (hn : 1 ≤ n)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ht : 0 < t := by unfold t jitScale; positivity
  have hκ0 : 0 < κ := by dsimp [κ]; linarith
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have heps : 0 < eps := mul_pos hD (Real.rpow_pos_of_pos hx0 _)
  have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
  have hδ := phase_trim_nonneg_bounds n hn hb
  change 0 ≤ κ ∧ κ ≤ 1 ∧ 1-κ ≤ (2*volume.real (tsupport μ))*x^(-2 : ℝ) at hδ
  rw [←hkc] at hδ
  obtain ⟨f,hf⟩ := exists_goodNoise (d := d) e hS ht
  let α := ENNReal.ofReal (x^(-2:ℝ))
  obtain ⟨r,hr,hs⟩ := separated_radius_by_product (by omega : 1 ≤ d) e hb (fun z hz => (hRδ z hz).1)
    hf (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx0 (-2:ℝ)))
  let v : ProcedureRow hq μ θ N sd :=
    ⟨e,f,r,(3*eps+B/2)⁻¹,hS,hN,hr,inv_pos.2 (by positivity),hf,hmargin⟩
  refine ⟨v,rfl,rfl,?_⟩
  have hpr : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hKfin := (KineticRiesz.Pro.ThMain.iid_energy hd hs0 hsd hpr
    (bump_contDiff hb (n := 0)).continuous (bump_hasCompactSupport hb)).1
  have hfi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMom
  have hω' (i) : gridWeight N sd i ≤ W*x^(-1 : ℝ) := by
    rw [Real.rpow_neg_one,←div_eq_mul_inv]
    exact (le_div_iff₀ hx0).2 (by simpa [x,mul_comm] using hω i)
  have hw (i) : gridWeight N sd i ≤ W/x := by simpa [Real.rpow_neg_one,div_eq_mul_inv] using hω' i
  have hww : (∑ i, gridWeight N sd i^2) ≤ W*x^(-1 : ℝ) := by
    calc
      _ ≤ ∑ i, gridWeight N sd i * (W*x^(-1 : ℝ)) :=
        Finset.sum_le_sum (fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hω' i) (gridWeight_nonneg _ _ _))
      _ = _ := by rw [←Finset.sum_mul,weight_sum_of_equiv e hN,one_mul]
  have hki : ∀ᵐ z ∂densMeas μ, (1/2:ℝ)*‖z.2‖^2 ≤ M := by
    unfold densMeas
    rw [ae_withDensity_iff (bump_contDiff hb (n := 0)).continuous.measurable.ennreal_ofReal]
    exact ae_of_all _ fun z hz => by
      have hz' : μ z ≠ 0 := fun hm => hz (by simp [hm])
      have hnorm := (norm_snd_le z).trans (hRδ z hz').1
      have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      change _ ≤ M at hMb
      nlinarith only [hq,hMb,hR]
  have hpre := trimmed_energy_event v hb hκ0 hM hp heps hB hpr hKfin hki hfi hC hMom
    (grid_clipped_mean_rate hx ha hb' hab (by linarith) hK hW hC hδ.1 hδ.2.1 hδ.2.2 hww)
    (by change (3*eps+B/2)*(3*eps+B/2)⁻¹ ≤ 1; rw [mul_inv_cancel₀ (by positivity)])
    (trimmed_actual_energy_inputs v hb hκ0 hR hE (by positivity : 0 ≤ W/x) hRδ hs0 hMb hw hown)
  have hvv := grid_clipped_variance_rate hx hW hD hvar hww
  have hvp := grid_clipped_tail_rate hx hC hκ hD htail
  have he :
      ((prodLaw (trimmed μ (trimScale n)) n).prod (configMeas f))
      {w | 1 < |(particleEnergy s (labelled hq e (latent e w))-vlasovEnergy s μ)*v.scale|} ≤
        ENNReal.ofReal ((64*W/D^2+2*C/D)*x^(-γ)) := by
    refine hpre.trans ((add_le_add (ENNReal.ofReal_le_ofReal hvv)
      (?_ : _ ≤ ENNReal.ofReal ((2*C/D)*x^(-γ)))).trans_eq ?_)
    · rw [←ENNReal.ofReal_pow hδ.1,←ENNReal.ofReal_inv_of_pos (pow_pos hκ0 _),
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_ofNat (n := 2),←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ←ENNReal.ofReal_div_of_pos (by positivity : 0 < 2*eps)]
      exact ENNReal.ofReal_le_ofReal hvp
    · rw [←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  refine (untrimmed_bad_le v hb hn hκ0 hs he).trans ?_
  have hα : (x^(-2 : ℝ)) ≤ x^(-γ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have htrim : K*x^(-1 : ℝ) ≤ K*x^(-γ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK
  rw [←hkc]
  refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hα) le_rfl)
    (ENNReal.ofReal_le_ofReal htrim)).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end KineticRiesz.Pro.PrMany
