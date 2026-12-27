module

public import BeyondBox.SiftTuples.Projection
public import BeyondBox.SiftTuples.Coordinate

/-!
# From one coordinate to the entire local box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι]

def box (a b : ι → ℕ) := Fintype.piFinset fun i => Ioc (a i) (b i)

def volume (a b : ι → ℕ) : ℝ := ∏ i, (b i - (a i : ℝ))

def record (P : ι → Finset ℕ) (C : ℕ) (x : ι → ℕ) := fun i => encode (P i) C (x i)

def baseLaw (P : ι → Finset ℕ) (C : ℕ) (x : ∀ i, Single (P i) C) : ℝ :=
  independent (fun i => @singleLaw (P i) C) x

def boxError (a b : ι → ℕ) (E : ι → ℝ) : ℝ :=
  ∑ i, E i * ∏ k ∈ univ.erase i, (b k - (a k : ℝ))

theorem unweighted_box {a b : ι → ℕ} {P : ι → Finset ℕ} {C : ℕ} {E : ι → ℝ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i)
    (he : ∀ i, (∑ x : Single (P i) C, |empirical (a i) (b i) (P i) C x -
      (b i - (a i : ℝ)) * singleLaw x|) ≤ E i) :
    (∑ x, |push (box a b) (record P C) (fun _ => 1) x -
      volume a b * baseLaw P C x|) ≤ boxError a b E := by
  let H (i : ι) := b i - (a i : ℝ)
  let f (i : ι) := empirical (a i) (b i) (P i) C
  let g (i : ι) (x : Single (P i) C) := H i * singleLaw x
  have hf : ∀ i x, 0 ≤ f i x := by
    intro i x
    unfold f empirical
    rw [push_one]
    positivity
  have hg : ∀ i x, 0 ≤ g i x := by
    intro i x
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab i))
      (div_nonneg (geoLaw_nonneg (hp i) x.1) (by norm_num))
  have mf : ∀ i, ∑ x, f i x ≤ H i :=
    fun i => (empirical_total (hab i) (P i) C).le
  have mg : ∀ i, ∑ x, g i x ≤ H i := by
    intro i
    unfold g
    rw [← mul_sum, singleLaw_sum, mul_one]
  have h := tensor_error hf hg mf mg he
  refine le_trans ?_ h
  refine sum_le_sum fun x _ => le_of_eq ?_
  have h₁ : push (box a b) (record P C) (fun _ => 1) x = independent f x :=
    push_box (fun i => Ioc (a i) (b i)) (fun i => encode (P i) C) x
  have h₂ : volume a b * baseLaw P C x = independent g x := by
    unfold independent g
    rw [prod_mul_distrib]
    rfl
  rw [h₁, h₂]

/-- Numerical hypotheses for the finite comparison of one interval. -/
structure CoordinateData (p : Finset ℕ) (a b C : ℕ) where
  D : ℕ
  t : ℕ
  j : ℕ
  δ : ℝ
  s : ℝ
  dpos : 0 < D
  cap : D < 2 ^ C
  bcap : b ≤ C
  nonneg : 0 ≤ δ
  input : LiouvilleInput t δ
  range : quotientRange p a D t j
  rankin : 0 ≤ s
  primePower : ∀ q ∈ p, (q : ℝ) ^ s ≤ 3 / 2

def CoordinateData.error {p : Finset ℕ} {a b C : ℕ} (d : CoordinateData p a b C) :=
  comparisonError p a b d.D d.j d.δ d.s

/-- A bounded test after weighting, uniform over all finite sets of output labels. -/
theorem box_projection {a b : ι → ℕ} {P : ι → Finset ℕ} {C : ℕ}
    (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p) (hab : ∀ i, a i ≤ b i)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    {γ : Type*} (A : Finset γ) (f : (∀ i, Single (P i) C) → γ)
    (v : (ι → ℕ) → ℝ) (w : (∀ i, Single (P i) C) → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hw : ∀ x, |w x| ≤ M)
    (hv : ∑ x ∈ box a b, |v x - w (record P C x)| ≤ E) :
    (∑ y ∈ A, |push (box a b) (f ∘ record P C) v y -
      push univ f (fun z => w z * (volume a b * baseLaw P C z)) y|) ≤
      E + M * boxError a b (fun i => (d i).error) := by
  refine weighted_projection (box a b) A (record P C) f v w
    (fun x => volume a b * baseLaw P C x) hM hw hv (unweighted_box hp hab ?_)
  intro i
  exact coordinate_comparison (hp i) (hab i) (d i).bcap (d i).dpos (d i).cap
    (d i).nonneg (d i).input (d i).range (d i).rankin (d i).primePower

end BeyondBox.SiftTuples
