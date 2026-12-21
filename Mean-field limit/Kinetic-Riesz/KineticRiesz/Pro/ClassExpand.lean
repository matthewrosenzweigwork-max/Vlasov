module
public import KineticRiesz.Pro.ClassOrder

/-! Algebra of eq:expand. The omitted scales are a difference of centered kernels.
The quadrature remainder uses the actual acceleration difference, including its bias. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Class
variable {d n : ℕ}

def qRate (V H : Fin n → Fin n → ℝ) (L : Fin n → Fin n → Pos d →L[ℝ] ℝ)
    (D : Fin n → Pos d) : ℝ :=
  unordered V - unordered H + ordered (fun i j => L i j (D i))

def pairAct (A : Fin n → Pos d →L[ℝ] ℝ) (k : Fin n → Fin n → Pos d) (i j : Fin n) : ℝ :=
  A i (k i j) + A j (k j i)

def quadErr (D b : Fin n → Pos d) (k : Fin n → Fin n → Pos d) (i : Fin n) : Pos d :=
  D i - (n : ℝ)⁻¹ • (∑ j ∈ Finset.univ.erase i, k i j) - b i

theorem eq_expand (V : Fin n → Fin n → ℝ) (A : Fin n → Pos d →L[ℝ] ℝ)
    (L : Fin n → Fin n → Pos d →L[ℝ] ℝ) (D b : Fin n → Pos d)
    (k kfar kb : Fin n → Fin n → Pos d) :
    (∑ i, A i (D i)) + qRate V (pairAct A kb) L D =
      unordered (pairAct A kfar) + unordered V +
      (∑ i, A i (b i)) + ordered (fun i j => L i j (b i)) +
      triple (fun i j l => L i l (k i j)) + diagonal (fun i j => L i j (k i j)) +
      (ordered (fun i j => A i (k i j - kfar i j - kb i j)) +
        (∑ i, A i (quadErr D b k i)) + ordered (fun i j => L i j (quadErr D b k i))) := by
  let f := fun i => (n : ℝ)⁻¹ • (∑ j ∈ Finset.univ.erase i, k i j)
  have he (i) : D i = f i + b i + quadErr D b k i := by unfold f quadErr; abel
  have hf : (∑ i, A i (f i)) = ordered (fun i j => A i (k i j)) := by
    simp only [f,ordered,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  have h1 : (∑ i, A i (D i)) =
      ordered (fun i j => A i (k i j)) + (∑ i, A i (b i)) + (∑ i, A i (quadErr D b k i)) := by
    rw [←hf,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he i,map_add,map_add]
  have h2 : ordered (fun i l => L i l (D i)) =
      triple (fun i j l => L i l (k i j)) + diagonal (fun i j => L i j (k i j)) +
      ordered (fun i j => L i j (b i)) + ordered (fun i j => L i j (quadErr D b k i)) := by
    rw [← fluct_triple,←ordered_add,←ordered_add]
    exact congrArg ordered (funext fun i => funext fun j => by rw [he i,map_add,map_add])
  have h3 : ordered (fun i j => A i (k i j - kfar i j - kb i j)) =
      ordered (fun i j => A i (k i j)) - unordered (pairAct A kfar) - unordered (pairAct A kb) := by
    have h4 := both_orders (fun i j => A i (kfar i j))
    have h5 := both_orders (fun i j => A i (kb i j))
    unfold pairAct
    rw [←h4,←h5]
    simp only [ordered,map_sub,Finset.sum_sub_distrib,mul_sub]
  rw [qRate,h1,h2,h3]
  ring

#print axioms eq_expand
