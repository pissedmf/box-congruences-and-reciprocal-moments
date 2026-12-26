module

public import BeyondBox.Size.Laurent

/-!
# A filtration by classes with bounded Laurent representatives
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

structure Window (U : Stream ι) where
  A : ∀ i, Subfield (U.F i)
  z : U.Terms
  nz : ∀ i, z i ≠ 0
  l : ι → ℕ
  u : ι → ℕ

namespace Window

variable (V : Window U)

def S (a : ℕ) (i : ι) := space (V.A i) (V.z i) (V.l i) (V.u i) a

instance finite (a : ℕ) (i : ι) : Module.Finite (V.A i) (V.S a i) := by
  unfold S
  infer_instance

def Short (a : ℕ) (x : U.Limit) :=
  ∃ y : U.Ring, U.take y = x ∧ ∀ᶠ i in U.l, U.read i y ∈ V.S a i

theorem one : V.Short 0 1 :=
  ⟨1,map_one _,Eventually.of_forall fun i => by rw [map_one]; exact Size.one (V.A i) (V.z i) _ _ 0⟩

theorem zero (a : ℕ) : V.Short a 0 :=
  ⟨0,map_zero _,Eventually.of_forall fun i => by rw [map_zero]; exact (V.S a i).zero_mem⟩

variable {V} {a b : ℕ} {x y : U.Limit}

theorem Short.mono (h : V.Short a x) (hle : a ≤ b) : V.Short b x := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy,he.mono fun _ ht => space_le _ _ _ _ hle ht⟩

theorem Short.add (h : V.Short a x) (g : V.Short a y) : V.Short a (x+y) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  refine ⟨p+q,map_add _ _ _,?_⟩
  filter_upwards [hp,hq] with i hi hj
  rw [map_add]
  exact (V.S a i).add_mem hi hj

theorem Short.neg (h : V.Short a x) : V.Short a (-x) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨-p,map_neg _ _,?_⟩
  filter_upwards [hp] with i hi
  rw [map_neg]
  exact (V.S a i).neg_mem hi

theorem Short.mul (h : V.Short a x) (g : V.Short b y) : V.Short (a+b) (x*y) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  refine ⟨p*q,map_mul _ _ _,?_⟩
  filter_upwards [hp,hq] with i hi hj
  rw [map_mul]
  exact product (V.nz i) hi hj

theorem Short.pow (h : V.Short a x) (n : ℕ) : V.Short (n*a) (x^n) := by
  induction n with
  | zero => rw [zero_mul,pow_zero]; exact V.one
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul h

theorem sum {J : Type*} (s : Finset J) (f : J → U.Limit)
    (h : ∀ j ∈ s, V.Short a (f j)) : V.Short a (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact V.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end Window

end BeyondBox.Size
