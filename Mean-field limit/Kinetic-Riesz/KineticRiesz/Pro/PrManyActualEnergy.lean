module
public import KineticRiesz.Pro.PrManyEnergyReference

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

theorem labelled_vertex (e : Fin N ≃ Vertex side) (Z : Config d n) (U : Config d N)
    (i : Fin n) (a : GridIdx (side i)) :
    labelled hq e (latent e (Z,U)) (e.symm ⟨i,a⟩) = vertexOf (hq := hq) e U i a (Z i) := by
  simp only [labelled, arrayMap,latent,vertexOf,Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]
  rfl

theorem cell_weight (hS : ∀ i j, 0 < side i j) (i : Fin n) :
    gridWeight N side i * (nodeMass (side := side) i)⁻¹ = (N:ℝ)⁻¹ := by
  change (nodeMass (side := side) i / (N:ℝ)) * _ = _
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (nodeMass_pos hS i).ne',one_mul]

theorem pair_weight (hS : ∀ i j, 0 < side i j) (i j : Fin n) :
    gridWeight N side i * gridWeight N side j *
      (nodeMass (side := side) i * nodeMass (side := side) j)⁻¹ = ((N:ℝ)^2)⁻¹ := by
  rw [mul_inv,mul_mul_mul_comm,cell_weight hS,cell_weight hS, ←mul_inv,pow_two]

/-- A single comparison of the actual unregularized energies. Only the
statistics on the reference side are clipped. The right side keeps the
deterministic same-grid bound and the actual distinct-grid clipping remainder. -/
theorem actual_energy_vs_clipped (e : Fin N ≃ Vertex side) (U : Config d N)
    (Z : Config d n) (hN : 0 < N) (hS : ∀ i j, 0 < side i j)
    {s M B : ℝ} (hkin : ∀ i (a : GridIdx (side i)),
      |(1/2:ℝ)*‖(vertexOf (hq := hq) e U i a (Z i)).2‖^2| ≤ M)
    (hown : (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i),
      |rieszPotential s ((vertexOf (hq := hq) e U i a (Z i)).1-
        (vertexOf (hq := hq) e U i b (Z i)).1)|) ≤ B) :
    |particleEnergy s (labelled hq e (latent e (Z,U))) -
      baselineClipped (hq := hq) e U s M Z| ≤ B/2+totalPairResidual (hq := hq) e U s M Z/2 := by
  classical
  let X := fun (i : Fin n) (a : GridIdx (side i)) => vertexOf (hq := hq) e U i a (Z i)
  let K := fun (i : Fin n) (a : GridIdx (side i)) => (1/2:ℝ)*‖(X i a).2‖^2
  let V := fun (i j : Fin n) (a : GridIdx (side i)) (b : GridIdx (side j)) =>
    rieszPotential s ((X i a).1-(X j b).1)
  let ω := gridWeight N side
  have hω := weight_sum_of_equiv e hN
  let D := fun (i j : Fin n) => ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), V i j a b
  let L := fun (i j : Fin n) => ∑ a : GridIdx (side i), ∑ b : GridIdx (side j), clip M (V i j a b)
  let E := (N:ℝ)⁻¹ * ∑ i, ∑ a, K i a
  have hK :
      (∑ p : Fin n × Fin n, ω p.1*ω p.2*kineticMean (hq := hq) e U M p.1 (Z p.1)) = E := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, ω i*ω j*((nodeMass (side := side) i)⁻¹*∑ a, clip M (K i a))) = E
    have hcl (i : Fin n) (a : GridIdx (side i)) : clip M (K i a) = K i a := clip_eq_of_abs_le (hkin i a)
    simp_rw [hcl]
    have hc (i : Fin n) : ω i * (nodeMass (side := side) i)⁻¹ = (N:ℝ)⁻¹ := cell_weight hS i
    have hω' : ∑ j, ω j = 1 := hω
    calc (∑ i, ∑ j, ω i*ω j*((nodeMass (side := side) i)⁻¹*∑ a, K i a))
        = ∑ i, (∑ j, ω j) * ((N:ℝ)⁻¹ * ∑ a, K i a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hc i]; ring
      _ = E := by
          rw [hω']; simp only [one_mul, E]; rw [Finset.mul_sum]
  have hP :
      (∑ p : Fin n × Fin n, ω p.1*ω p.2*((1/2:ℝ)*distinctPairMean (hq := hq) e U s M p.1 p.2
        (Z p.1) (Z p.2))) =
      (1/2:ℝ)*((N:ℝ)^2)⁻¹*∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, L i j := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : ω i*ω i*((1/2:ℝ)*distinctPairMean (hq := hq) e U s M i i (Z i) (Z i)) = 0 := by
      simp [distinctPairMean]
    rw [h0,zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [if_neg hi,distinctPairMean,L,V,X,ω]
    rw [← pair_weight hS i j]
    ring
  have hbase : baselineClipped (hq := hq) e U s M Z =
      E+(1/2:ℝ)*((N:ℝ)^2)⁻¹*∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, L i j := by
    simp_rw [baselineClipped,clippedKernel,mul_add,Finset.sum_add_distrib]
    rw [hK,hP]
  have hphys : particleEnergy s (labelled hq e (latent e (Z,U))) =
      E+(1/2:ℝ)*((N:ℝ)^2)⁻¹*(∑ i : Fin n, D i i) +
        (1/2:ℝ)*((N:ℝ)^2)⁻¹*∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j := by
    rw [grid_energy_identity e]; simp_rw [labelled_vertex]
    change _+_*(∑ i : Fin n, ∑ j : Fin n, D i j) = _
    have hd : (∑ i : Fin n, ∑ j : Fin n, D i j) =
        (∑ i : Fin n, D i i)+(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j) := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hE : (2*(N:ℝ))⁻¹*(∑ i, ∑ a, ‖(X i a).2‖^2) = E := by
      unfold E K
      simp_rw [←Finset.mul_sum]
      rw [← mul_assoc, mul_inv, show (2:ℝ)⁻¹ = 1/2 by norm_num,mul_comm (1/2:ℝ)]
    rw [hE,hd]; ring
  rw [hphys,hbase]
  have hdiag :
      |((N:ℝ)^2)⁻¹*(∑ i, D i i)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (?_ : ∑ i, |D i i| ≤ ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i), |V i i a b|))
      (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans ?_
    · exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    · simpa only [pow_two,mul_inv,mul_assoc] using hown
  have hoff :
      |((N:ℝ)^2)⁻¹*(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (D i j - L i j))| ≤
        totalPairResidual (hq := hq) e U s M Z := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)]
    unfold totalPairResidual
    rw [← mul_assoc,← mul_inv,← pow_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    unfold D L
    simp_rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
  have he :
      E+ (1/2:ℝ)*((N:ℝ)^2)⁻¹*(∑ i, D i i) +
        (1/2:ℝ)*((N:ℝ)^2)⁻¹*(∑ i, ∑ j ∈ Finset.univ.erase i, D i j) -
      (E+(1/2:ℝ)*((N:ℝ)^2)⁻¹*(∑ i, ∑ j ∈ Finset.univ.erase i, L i j)) =
      (1/2:ℝ)*(((N:ℝ)^2)⁻¹ * ∑ i, D i i) +
      (1/2:ℝ)*(((N:ℝ)^2)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, (D i j-L i j)) := by
    simp_rw [Finset.sum_sub_distrib]; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hdiag hoff ⊢
  linarith only [hdiag,hoff]

end KineticRiesz.Pro.PrMany
