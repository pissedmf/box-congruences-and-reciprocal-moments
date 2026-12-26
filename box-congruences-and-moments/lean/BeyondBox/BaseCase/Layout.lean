module

public import BeyondBox.Height.Conflict
public import BeyondBox.Sparse.ScalarSets
public import BeyondBox.Mixed.Family
public import BoxMoments.Witness.Integral

/-!
# From scalar exponents to block degrees

The layout identifies the rows of the measured outputs. Path systems
are exactly the polynomial systems of the Box library.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

def blockDegrees (b : ι → J) (e : ι → ℕ) (j : J) :=
  ∑ i, if b i = j then e i else 0

structure Layout (ι : Type*) [Fintype ι] [DecidableEq ι] (W : J → Type*)
    (Λ : Finset (J → ℕ)) where
  b : ι → J
  row : ∀ i, W (b i)
  all : Function.Bijective (fun i => (⟨b i,row i⟩ : Σ j, W j))
  Γ : Finset (ι → ℕ)
  window : Path.Window Γ
  support : ∀ e ∈ Γ, blockDegrees b e ∈ Λ

variable (L : Layout ι W Λ)

def Layout.read (y : Values W p) (i) := y (L.b i) (L.row i)

def Layout.Presents (F : Family W) : Prop :=
  ∀ p [Fact p.Prime] R, F p R → ∃ G : Path.Systems ι p,
    ∀ k y, R k y → ∃ x : ι → ℤ, (∀ i, (x i : ZMod p) = L.read y i) ∧ Path.Good L.Γ G k x

omit [∀ j, Fintype (W j)] in
theorem Layout.weight (e : ι → ℕ) (θ : J → ℝ) :
    Cluster.weight e (θ ∘ L.b) = ∑ j, (blockDegrees L.b e j:ℝ) * θ j := by
  simp only [blockDegrees,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  unfold Cluster.weight
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem Layout.degree [Nonempty ι] : 0 < Cluster.degree L.Γ := by
  let i := Classical.arbitrary ι
  have h := le_sup (s := L.Γ) (f := fun e => ∑ j, e j) (L.window.axes i)
  simpa [Pi.single_apply,Cluster.degree,Nat.succ_le_iff] using h

omit [∀ j, Fintype (W j)] in
theorem Layout.strict (hd : Strict Λ N θ) (hN : 1 < N) (e : L.Γ) :
    Cluster.weight e.val (θ ∘ L.b) < 1 - ((1/(4*N):ℚ):ℝ) := by
  rw [L.weight]
  refine (hd _ (L.support _ e.property)).trans_lt ?_
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  push_cast
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

end BeyondBox.BaseCase
