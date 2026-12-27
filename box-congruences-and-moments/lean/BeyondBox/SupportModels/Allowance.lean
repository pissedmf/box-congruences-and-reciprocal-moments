module

public import BeyondBox.SupportModels.Rows
public import BoxMoments.Relative.Functions
public import BoxMoments.Relative.Orders

/-!
# Clearing poles in the measured affine system
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Poles

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Congruence

open Relative

variable {Y : Polarized G} {C : Coordinates Y}

/-- Valuations on the finite set of prime divisors on the chosen model.
Only coordinate poles need to be given as input. -/
structure Orders (L : Layout ι W Λ) {G : B.Chart r (L.Slots D)}
    {Y : Polarized G} (C : Coordinates Y) where
  anchor : L.Γ
  place : Fin Y.n → Poles.Place ℚ G.FieldOf
  coordinate : ∀ a t, ↑(-(C.divisor t a)) ≤ (place a).v (G.read t)

namespace Orders

variable (L C)

def shift (i : ι) := C.Z (.inr (.inr (.inl i)))

def cost (j : Fin r) (i : ι) (d : D (L.b i)) :=
  C.H j ⟨L.b i,d⟩ + C.Z (.inr (.inl ⟨i,d⟩))

def H (j : Fin r) (i : ι) := shift L C i + ∑ d, cost L C j i d

def coeff (e : Systems.Entries L.Γ) := C.Z (.inr (.inr (.inr e)))

def poles := (∑ i : Fin r × ι, H L C i.1 i.2) + ∑ e, coeff L C e

theorem shift_nonneg (i) : 0 ≤ shift L C i := C.nonnegative _

theorem cost_nonneg (j i d) : 0 ≤ cost L C j i d :=
  add_nonneg (C.nonnegative _) (C.nonnegative _)

theorem shift_le (j i) : shift L C i ≤ H L C j i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => cost_nonneg L C j i _)

theorem cost_le (j i d) : cost L C j i d ≤ H L C j i :=
  (single_le_sum (f := cost L C j i) (fun _ _ => cost_nonneg L C j i _)
    (mem_univ d)).trans (le_add_of_nonneg_left (shift_nonneg L C i))

theorem nonnegative (j i) : 0 ≤ H L C j i :=
  (shift_nonneg L C i).trans (shift_le L C j i)

theorem sites : 0 ≤ ∑ i : Fin r × ι, H L C i.1 i.2 :=
  sum_nonneg fun _ _ => nonnegative L C _ _

theorem base : 0 ≤ ∑ e, coeff L C e := sum_nonneg fun _ _ => C.nonnegative _

theorem pos : 0 ≤ poles L C := add_nonneg (sites L C) (base L C)

theorem output_le (j i) : H L C j i ≤ poles L C :=
  (single_le_sum (f := fun i : Fin r × ι => H L C i.1 i.2)
    (fun _ _ => nonnegative L C _ _) (mem_univ (j,i))).trans
      (le_add_of_nonneg_right (base L C))

theorem coeff_le (e) : coeff L C e ≤ poles L C :=
  (single_le_sum (f := coeff L C) (fun _ _ => C.nonnegative _) (mem_univ e)).trans
    (le_add_of_nonneg_left (sites L C))

end Orders

end Congruence

end Poles

section Clear

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Congruence

open Relative

variable {Y : Polarized G} {C : Coordinates Y}

namespace Orders

open MvPolynomial

variable (A : Orders L C)

def inputs (j : Fin r) (t : Witness.Vars L.Γ) :=
  algebraMap G.M.R G.FieldOf (Rows.inputs L G.M j t)

theorem bound (a : Fin Y.n) (j : Fin r) (i : ι) :
    ↑(-(H L C j i a)) ≤
      (A.place a).v (algebraMap G.M.R G.FieldOf (Rows.output L G.M j i)) := by
  have hd (d : D (L.b i)) : ↑(-(H L C j i a)) ≤
      (A.place a).v (G.read (.inr (j,⟨L.b i,d⟩)) * G.read (.inl (.inr (.inl ⟨i,d⟩)))) := by
    refine le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (cost_le L C j i d a))) ?_
    rw [cost,Pi.add_apply,neg_add,WithTop.coe_add,(A.place a).v.map_mul]
    exact add_le_add (A.coordinate a _) (A.coordinate a _)
  have hs (s : Finset (D (L.b i))) : ↑(-(H L C j i a)) ≤ (A.place a).v
      (∑ d ∈ s, G.read (.inr (j,⟨L.b i,d⟩)) * G.read (.inl (.inr (.inl ⟨i,d⟩)))) := by
    induction s using Finset.induction_on with
    | empty => simp [(A.place a).v.map_zero]
    | @insert d s hd' ih =>
      rw [sum_insert hd']
      exact (A.place a).v.map_le_add (hd d) ih
  simp only [Rows.output,_root_.map_add,map_sum,_root_.map_mul]
  apply (A.place a).v.map_le_add (hs univ)
  exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (shift_le L C j i a)))
    (A.coordinate a (.inl (.inr (.inr (.inl i)))))

theorem all (a : Fin Y.n) (j : Fin r) (t : Witness.Vars L.Γ) :
    ↑(-(poles L C a)) ≤ (A.place a).v (inputs (G := G) j t) := by
  rcases t with t|i
  · exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (coeff_le L C t a)))
      (A.coordinate a (.inl (.inr (.inr (.inr t)))))
  exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg (output_le L C j i a))) (A.bound a j i)

include A in
theorem detected (j : Fin r) (K : ℕ) :
    ∃ b ∈ Witness.tests L.Γ K,
      eval₂Hom (Int.castRingHom G.FieldOf) (inputs (G := G) j) b ≠ 0 := by
  have he : eval₂Hom (Int.castRingHom G.FieldOf) (inputs (G := G) j) =
      (algebraMap G.M.R G.FieldOf).comp (Rows.test L G.M j) := by
    apply ringHom_ext
    · intro n
      simp [Rows.test]
    intro k
    simp [Rows.test,inputs]
  obtain ⟨b,hb,h⟩ := Rows.witness L G.M j A.anchor K
  rw [he]
  exact ⟨b,hb,(map_ne_zero_iff _ (IsFractionRing.injective G.M.R G.FieldOf)).mpr h⟩

def J₀ (K : ℕ) (j : Fin r) : Div Y.n :=
  fun a => least (A.place a) (A.detected j K) + (Relative.degree (Witness.tests L.Γ K) : ℤ) * poles L C a

theorem cleared_nonneg (K : ℕ) (j : Fin r) : 0 ≤ A.J₀ K j :=
  fun a => Relative.cleared (A.place a) (x := inputs (G := G) j)
    (A.detected j K) (pos L C a) (A.all a j)

def allowance (K N : ℕ) : Div Y.n := N • (poles L C + ∑ j, A.J₀ K j)

theorem effective (K N : ℕ) : 0 ≤ A.allowance K N :=
  nsmul_nonneg (add_nonneg (pos L C) (sum_nonneg fun j _ => A.cleared_nonneg K j)) N

end Orders

end Congruence

end Clear

end BeyondBox.SupportModels
