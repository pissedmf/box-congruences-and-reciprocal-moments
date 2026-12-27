module

public import BeyondBox.SparseApplications.Mass
public import BeyondBox.SparseApplications.Labels

/-!
# The measured curve inequality for every positive-degree observation
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

open scoped Pointwise

variable {α ι J : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] {W : J → Type*} [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {p d r : ℕ} [Fact p.Prime] {K M Φ ε : ℝ}
  {L : Layout ι W Λ} {F : Equations ι p} {P : ι → Poly p}

def constant (k : Fin d → ℕ) (A : Fin d → ℝ) (m r : ℕ) (K : ℝ) : ℝ :=
  ∑ i, expense i.val (k i) m r K * A i

omit [DecidableEq ι] [Nonempty ι] in
theorem degree (c : ι → ZMod p) (h : ∀ i, (P i).natDegree ≤ d) :
    (polynomial c P).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (h i)

theorem bound (C : CurveData F d r) (hP : Geometric.OnePlace (geometricPoints F) P)
    (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported L.Γ Q)
    (k : Fin d → ℕ) (A : Fin d → ℝ) (ha : ∀ i, 1 ≤ A i)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (hΦ : 1 ≤ Φ) (hε : 0 ≤ ε)
    (S : Finset (Values W p)) (hs : S.Nonempty) (hd : ((S+S).card : ℝ) ≤ K * S.card)
    (y : α → Values W p) (hy : ∀ a, y a ∈ S) (hz : ∀ a, Root F (L.read (y a)))
    (hm : BeyondBox.Grid.Mass (L.read ∘ y) Φ)
    (ht : ∀ i : Fin d, TupleBound L.Γ (k i) (i.val+1) (L.read ∘ y) (A i * M^ε * Φ))
    (c : ι → ZMod p) (hc : 0 < (polynomial c P).natDegree) :
    (Fintype.card α : ℝ) ≤ constant k A (Fintype.card ι) r K * M^ε * Φ *
      Curves.root (polynomial c P).natDegree (S.image (functional L c)).card := by
  have hdeg := degree c (C.hyperplane P hP).1
  let j : Fin d := ⟨(polynomial c P).natDegree - 1,by omega⟩
  have hj : (polynomial c P).natDegree = j.val+1 := (Nat.sub_add_cancel hc).symm
  have h₀ : Φ ≤ A j * M^ε * Φ := le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (ha j) (Real.one_le_rpow hM hε))
  have hm' : BeyondBox.Grid.Mass (L.read ∘ y) (A j * M^ε * Φ) := fun x => (hm x).trans h₀
  have h := labels C hP L.window hf hz hj (ht j) hm' (zero_le_one.trans (hΦ.trans h₀)) hK hs hd
    (l := functional L c) (fun a => mem_image_of_mem _ (hy a))
  have hh : expense j.val (k j) (Fintype.card ι) r K * A j ≤
      constant k A (Fintype.card ι) r K := by
    unfold constant
    refine single_le_sum (f := fun i : Fin d =>
      expense i.val (k i) (Fintype.card ι) r K * A i) ?_ (mem_univ j)
    intro i _
    have := ha i
    unfold expense Curves.root
    positivity
  rw [hj]
  simp only [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
      (by positivity)) (by unfold Curves.root; positivity))

theorem sets (r : ℕ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h : ∀ i : Fin d, SetInput L (i.val+1) K ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (S : Sets W p), (∀ i, (S i).Nonempty) →
      (∀ i, Doubling (S i) K) → ∀ F : Equations ι p, CurveData F d r →
      (∀ Q ∈ F, BoxMoments.Grid.Supported L.Γ Q) → ∀ E ⊆ Fintype.piFinset S,
      (∀ y ∈ E, Root F (L.read y)) → ∀ θ, Admissible Λ θ →
      ∀ P, Geometric.OnePlace (geometricPoints F) P →
      ∀ c, 0 < (polynomial c P).natDegree →
        (E.card : ℝ) ≤ B * size S^ε * shape S θ *
          Curves.root (polynomial c P).natDegree
            ((Fintype.piFinset S).image (functional L c)).card := by
  choose k A ha ht using fun i => set_tuples hε (h i)
  refine ⟨constant k A (Fintype.card ι) r (∏ _ : J, K),?_⟩
  intro p hp S hs hd F C hf E hE hz θ hθ P hP c hc
  obtain ⟨hM,hΦ⟩ := set_price (θ := θ) hs
  have hm : BeyondBox.Grid.Mass (L.read ∘ (Subtype.val : E → Values W p)) (shape S θ) :=
    fun y => (BeyondBox.Grid.mass_one
      ((read_injective L).comp Subtype.val_injective) y).trans hΦ
  have hd' (j : J) : ((S j + S j).card : ℝ) ≤ K * (S j).card := by
    have hh := hd j
    unfold Doubling at hh
    convert! hh using 6
  have hD := product_doubling (S := S) (fun _ => K) hd'
  simpa only [Fintype.card_coe] using
    bound C hP hf k A ha (prod_nonneg fun _ _ => hK) hM hΦ hε _
      (nonempty hs) hD (Subtype.val : E → Values W p)
      (fun x => hE x.property) (fun x => hz x.val x.property) hm
      (fun i => ht i p S hs hd E hE θ hθ) c hc

end Weighted

end BeyondBox.SparseApplications
