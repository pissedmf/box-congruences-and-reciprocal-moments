module

public import BeyondBox.SparseApplications.Curve
public import BeyondBox.SparseApplications.Scalar

/-!
# Uniform amplification over all positive coordinate degrees
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K ε : ℝ} {d r : ℕ}
  {Λ : Finset (ι → ℕ)} {p : ℕ} [Fact p.Prime]

def ComparisonFor (Λ : Finset (ι → ℕ)) (d : ℕ) (K ε : ℝ) :=
  ScalarInput Λ K ε ∧
  ∀ j : Fin d, ScalarInput (copies (Fin (j.val+1)) Λ) K ε

def CurveBound (F : Equations ι p) (S : ι → Finset (ZMod p))
    (E : Finset (ι → ZMod p)) (B : ℝ) :=
  ((¬∃ f, Geometric.Path (geometricPoints F) f) → (E.card : ℝ) ≤ B) ∧
  ∀ P, Geometric.OnePlace (geometricPoints F) P →
    ∀ i, 0 < (P i).natDegree →
      (E.card : ℝ) ≤ B * root (P i).natDegree (S i).card

omit [Fintype ι] [DecidableEq ι] in
theorem CurveBound.mono {S : ι → Finset (ZMod p)} {F : Equations ι p}
    {E : Finset (ι → ZMod p)} {A B : ℝ} (h : CurveBound F S E A) (hab : A ≤ B) :
    CurveBound F S E B :=
  ⟨fun hn => (h.1 hn).trans hab,fun P hp i hi => (h.2 P hp i hi).trans
    (mul_le_mul_of_nonneg_right hab (by unfold root; positivity))⟩

theorem independent (r : ℕ) (hK : 0 ≤ K) (he : 0 ≤ ε) (hw : Path.Window Λ)
    (h : ComparisonFor Λ d K ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (F : Equations ι p),
      CurveData F d r → (∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q) →
      ∀ S : ι → Finset (ZMod p), (∀ i, (S i).Nonempty) →
      (∀ i, ((S i+S i).card : ℝ) ≤ K * (S i).card) → Path.Fits Λ (lengths S) p →
      ∀ E ⊆ box S, (∀ x ∈ E, Root F x) →
        CurveBound F S E (B * ((box S).card : ℝ)^ε) := by
  obtain ⟨k,A,_,hA⟩ := uniform h.1
  choose l C hc hu using fun i => uniform (h.2 i)
  let D (i : Fin d) := Curves.cost i.val (l i) (Fintype.card ι) K * C i + r
  let B := max A (∑ i, D i)
  have hD (i : Fin d) : 0 ≤ D i := by
    have := hc i
    unfold D Curves.cost root
    positivity
  have hd (i : Fin d) : D i ≤ B :=
    (single_le_sum (f := D) (fun i _ => hD i) (mem_univ i)).trans (le_max_right _ _)
  refine ⟨B,?_⟩
  intro p hp F G hf S hs hs' hfit E hE hx
  have hM : 1 ≤ ((box S).card : ℝ)^ε := by
    apply Real.one_le_rpow _ he
    rw [card_box,Nat.cast_prod]
    exact one_le_prod₀ fun i _ => Nat.one_le_cast.mpr (hs i).card_pos
  constructor
  · intro hn
    exact (Curves.scalar (hA p S hs hs') hs hfit hf E hE hx
      (fun _ _ => rigid_of_no_path hn)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro P hP i hi
  let j : Fin d := ⟨(P i).natDegree-1,by have := (G.hyperplane _ hP).1 i; omega⟩
  have hj : (P i).natDegree = j.val+1 := (Nat.sub_add_cancel hi).symm
  obtain ⟨X,hX,hr,u,hparam⟩ := G.remove hP (l j) hx
  have hcop := hu j p (fun v => S v.2) (fun _ => hs _) (fun _ => hs' _)
  have hv : (box (fun v : Fin (j.val+1) × ι => S v.2)).card =
      (box (copied (j.val+1) S)).card := by simp [card_box,copied]
  rw [hv] at hcop
  have hbound := Curves.curve (hc j) he hw hf hs hfit hcop E X (hX.trans hE)
    hr u P hparam hj hK (hs' i)
  have hr' : 1 ≤ root (P i).natDegree (S i).card :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (hs i).card_pos) (by positivity)
  let R := ((box S).card : ℝ)^ε * root (P i).natDegree (S i).card
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hM hr'
  have ht := mul_le_mul_of_nonneg_right (hd j) (zero_le_one.trans hR)
  have hu' := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) hR
  rw [← hj] at hbound
  rw [mul_assoc]
  refine hbound.trans (le_trans ?_ ht)
  unfold D
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) hu'
  unfold R
  ring

end BeyondBox.SparseApplications
