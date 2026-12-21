module
public import KineticRiesz.Ext.KRTraj.Contract
public import KineticRiesz.Ext.KRLaw.Pack
public import KineticRiesz.LaneG.PerturbP2Core
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)


structure Params (d n : ℕ) (s lam h B R η c K ℓ A L : ℝ) : Prop where
  hs : 0 < s
  hlam : 0 < lam
  hh : 0 < h
  hB : 0 < B
  hc : 0 < c
  hl : 0 < ℓ
  het : 0 ≤ η
  het1 : η ≤ 1
  hd : s + η < d
  hR : B ≤ R
  hK : 0 ≤ K
  hA : 0 ≤ A
  hL : 0 ≤ L
  hb1 : lam / (2*n : ℕ) * (2 * packK d (s+η) R * B ^ (-((d:ℝ) + (1-η)))) ≤ A
  hb2 : lam / (2*n : ℕ) * (s + 3) * 4 * (2 * packK d (s+η) R * B ^ (-((d:ℝ) + (2-η)))) ≤ L
  sml : L * ((2*h)^2 * Real.exp (K/2)) ≤ 1/4
  smA : 2 * A * ((2*h)^2 * Real.exp (K/2)) ≤ B
  smC : 2 * A * (2*h) * Real.exp (K/2) ≤ c / 2
  barrier : ∀ t : ℝ, 2 * Mint s lam 2 (2*n) (2*c*(ℓ + |t|)) * t^2 ≤
    1 / 4 + K * t ^ 2 * ℓ ^ 2 / (ℓ ^ 2 + t ^ 2) ^ 2

structure Free (s lam h B R c ℓ : ℝ) (τ : Fin n → ℝ) (g : ℝ → Config d (2*n)) : Prop where
  ht : ∀ i, |τ i| ≤ h / 3
  hg : ∀ t, HasDerivAt g (intField s lam (g t)) t
  hsep : ∀ t ∈ Icc (-h) h, ∀ j k : Fin (2*n), j ≠ k → grpOf k = grpOf j →
    2*c*(ℓ + |t-τ (grpOf j)|) ≤ ‖(g t j).1 - (g t k).1‖
  hext : ∀ t ∈ Icc (-h) h, ∀ j k : Fin (2*n), grpOf j ≠ grpOf k →
    4*B ≤ ‖(g t j).1 - (g t k).1‖
  hb : ∀ t ∈ Icc (-h) h, ∀ j, ‖(g t j).1‖ ≤ R / 2 - B

structure Tube (h B R c ℓ : ℝ) (τ : Fin n → ℝ) (t : ℝ) (X : Config d (2*n)) : Prop where
  hsep : ∀ j k : Fin (2*n), j ≠ k → grpOf k = grpOf j →
    c*(ℓ + |t-τ (grpOf j)|) ≤ ‖(X j).1 - (X k).1‖
  hext : ∀ j k : Fin (2*n), grpOf j ≠ grpOf k →
    2*B ≤ ‖(X j).1 - (X k).1‖
  hb : ∀ j, ‖(X j).1‖ ≤ R / 2

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t : ℝ} {X Y : Config d (2*n)}

theorem scale_le (hK : 0 ≤ K) (hl : 0 < ℓ) {T u : ℝ} (hu : |u| ≤ T) :
    scale K ℓ u ≤ T^2 * Real.exp (K/2) := by
  unfold scale
  rw [← sq_abs u]
  have := abs_nonneg u
  gcongr
  exact barrierPhi_le hK hl _

theorem shift_le (hτ : ∀ i, |τ i| ≤ h / 3) (ht : t ∈ Icc (-h) h) (j : J) :
    |t - τ (grpOf j)| ≤ 2*h := by
  have := (abs_le.mp (hτ (grpOf j)))
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

include H G in
theorem inTube (ht : t ∈ Icc (-h) h)
    (hx : ∀ j, ‖(X j).1 - (g t j).1‖ ≤ 2*A * scale K ℓ (t-τ (grpOf j))) :
    Tube h B R c ℓ τ t X := by
  have ha := H.hA
  have hc := H.hc
  have hl := H.hl
  have hu (j) := shift_le G.ht ht j
  have hb (j) : ‖(X j).1 - (g t j).1‖ ≤ B :=
    (hx j).trans ((mul_le_mul_of_nonneg_left (scale_le H.hK hl (hu j)) (by positivity)).trans H.smA)
  have hd (j k) : ‖(g t j).1 - (g t k).1‖ ≤
      ‖(X j).1 - (g t j).1‖ + ‖(X j).1 - (X k).1‖ + ‖(X k).1 - (g t k).1‖ := by
    rw [norm_sub_rev (X j).1 (g t j).1]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X k).1 _).trans (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (X j).1 _) _)
  have he' (j) : ‖(X j).1 - (g t j).1‖ ≤ c/2 * |t-τ (grpOf j)| := by
    refine (hx j).trans ?_
    let u := t-τ (grpOf j)
    calc
      _ = (2*A*|u| * Real.exp (barrierPhi K ℓ u)) * |u| := by
        unfold scale
        rw [← sq_abs (t-τ (grpOf j))]; dsimp [u]; ring
      _ ≤ (2*A*(2*h) * Real.exp (K/2)) * |u| := by
        have hh := H.hh
        gcongr
        · exact hu j
        · exact barrierPhi_le H.hK hl _
      _ ≤ _ := mul_le_mul_of_nonneg_right H.smC (abs_nonneg _)
  constructor
  · intro j k hn hkj
    have hk := he' k
    rw [hkj] at hk
    linarith [G.hsep t ht j k hn hkj,hd j k,he' j,mul_pos hc hl]
  · intro j k hne
    linarith [G.hext t ht j k hne, hd j k,hb j,hb k]
  · intro j
    linarith [norm_le_norm_sub_add (X j).1 (g t j).1, hb j, G.hb t ht j]

include H in
theorem cf (hX : Tube h B R c ℓ τ t X) : NoCollision X := by
  intro j k hne
  apply sub_ne_zero.mp
  apply norm_pos_iff.mp
  have hc := H.hc
  have hl := H.hl
  have hB := H.hB
  by_cases hg : grpOf k = grpOf j
  · exact lt_of_lt_of_le (by positivity) (hX.hsep j k hne hg)
  · exact lt_of_lt_of_le (by positivity) (hX.hext j k (Ne.symm hg))

