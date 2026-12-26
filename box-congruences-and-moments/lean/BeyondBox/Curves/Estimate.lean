module

public import BeyondBox.Curves.Normalize
public import BeyondBox.Grid.Avoid

/-!
# Curve counts from the sparse comparison

The constant is uniform in the prime and polynomial coefficients.
The singular contribution is added once. If the degree of the observed
coordinate is e, the factor contributed by its set is N^(1/e).
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Curves

open scoped Pointwise

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {Λ : Finset (ι → ℕ)} {p k n : ℕ} [Fact p.Prime]
  {F : Equations ι p} {x : α → ι → ZMod p} {u : α → Closure p}
  {P : ι → Poly p} {S : ι → Finset (ZMod p)} {C B : ℝ}

def threshold (n k : ℕ) := (all_degrees.{0} n k).choose

def cost (n k m : ℕ) (C : ℝ) : ℝ :=
  root (n+1) (2*C^(n+1)) + 2 * (threshold n k : ℝ) + (threshold n k : ℝ)^m

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem ample {i : ι} (h : Parametrized F k x u P) (hin : Function.Injective x)
    (hi : (P i).natDegree = n+1) (hp : threshold n k < p) :
    Function.Injective u ∧
    ∃ Q : MvPolynomial (Fin (n+1)) (Closure p), Q ≠ 0 ∧ Q.totalDegree ≤ threshold n k ∧
      ∀ z, Moves (P i) k z → MvPolynomial.eval z Q = 0 := by
  constructor
  · intro a b he
    apply hin
    funext j
    apply (algebraMap (ZMod p) (Closure p)).injective
    rw [h.image,h.image,he]
  · have hl (a) (ha : 0 < a) (hb : a ≤ threshold n k) : (a : Closure p) ≠ 0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff _ p]
      exact Nat.not_dvd_of_pos_of_lt ha (hb.trans_lt hp)
    exact (all_degrees.{0} n k).choose_spec (Closure p) hl (P i) hi

theorem by_slices (h : Parametrized F k x u P)
    (hin : Function.Injective x) (hx : ∀ a, x a ∈ box S)
    (hs : ∀ i, (S i).Nonempty)
    {i : ι} (hi : (P i).natDegree = n+1)
    (htuple : Slices (P i) k (n+1) u (fun a => x a i) (B^(n+1)))
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hd : ((S i + S i).card : ℝ) ≤ C * (S i).card) :
    (Fintype.card α : ℝ) ≤ cost n k (Fintype.card ι) C * B * root (n+1) (S i).card := by
  have hR : 1 ≤ root (n+1) (S i).card :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (hs i).card_pos) (by positivity)
  have hr := zero_lt_one.trans_le hR
  have h₀ : 0 ≤ root (n+1) (2*C^(n+1)) := by unfold root; positivity
  have hbase := one_le_mul_of_one_le_of_one_le hB hR
  have hu := zero_lt_one.trans_le hB
  by_cases hp : threshold n k < p
  · obtain ⟨hu',Q,hq,hb,hj⟩ := ample h hin hi hp
    have ht := moments (by norm_num) (BeyondBox.Grid.mass_one hu') (by positivity)
      (sum_observed (v := fun a => x a i) (S := S i) (fun a => mem_box.mp (hx a) i)) htuple hq hj
    have ha := absorb (x := (Fintype.card α : ℝ)) (n := n)
      (Nat.cast_nonneg _) hu.le (pow_nonneg hC (n+1)) (Nat.cast_nonneg (S i).card)
      (Nat.cast_nonneg (threshold n k)) (ht.trans (add_le_add
        (mul_le_mul_of_nonneg_right (growth (hs i) hd (n+1)) (by positivity))
        (mul_le_mul_of_nonneg_right (by rw [mul_one]; exact Nat.cast_le.mpr hb) (by positivity))))
    refine ha.trans ?_
    have hl' := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (threshold n k : ℝ)) hbase
    have he := mul_nonneg (by positivity : 0 ≤ (threshold n k : ℝ)^Fintype.card ι)
      (zero_le_one.trans hbase)
    unfold cost
    linarith only [hl',he]
  · have hl' := Fintype.card_le_of_injective x hin
    rw [Fintype.card_fun,ZMod.card] at hl'
    have h' : (Fintype.card α : ℝ) ≤ (threshold n k : ℝ)^Fintype.card ι := by
      exact_mod_cast hl'.trans (Nat.pow_le_pow_left (le_of_not_gt hp) _)
    rw [mul_assoc]
    exact h'.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hbase))

theorem scaled_points (h : Parametrized F k x u P)
    (hin : Function.Injective x) (hx : ∀ a, x a ∈ box S)
    (hw : Path.Window Λ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q)
    (hs : ∀ i, (S i).Nonempty) {L : ι → ℝ}
    (hp : ∀ i, 1 ≤ L i) (hv : ∀ i, L i ≤ (S i).card) (hl : Path.Fits Λ L p)
    (hc : Sparse.Comparison p (fun j : Fin (n+1) × ι => lifts (S j.2))
      (copies (Fin (n+1)) Λ) k (B^(n+1)))
    {i : ι} (hi : (P i).natDegree = n+1)
    (hB : 1 ≤ B * penalty S L) (hC : 0 ≤ C) (hd : ((S i + S i).card : ℝ) ≤ C * (S i).card) :
    (Fintype.card α : ℝ) ≤ cost n k (Fintype.card ι) C * (B * penalty S L) * root (n+1) (S i).card := by
  refine by_slices h hin hx hs hi ?_ hB hC hd
  rw [mul_pow]
  exact scaled_slices h hin hx hw hf hs hp hv hl hc (show 0 < (P i).natDegree by omega)

theorem points (h : Parametrized F k x u P)
    (hin : Function.Injective x) (hx : ∀ a, x a ∈ box S)
    (hw : Path.Window Λ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q)
    (hs : ∀ i, (S i).Nonempty) (hl : Path.Fits Λ (lengths S) p)
    (hc : Sparse.Comparison p (fun j : Fin (n+1) × ι => lifts (S j.2))
      (copies (Fin (n+1)) Λ) k (B^(n+1)))
    {i : ι} (hi : (P i).natDegree = n+1)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hd : ((S i + S i).card : ℝ) ≤ C * (S i).card) :
    (Fintype.card α : ℝ) ≤ cost n k (Fintype.card ι) C * B * root (n+1) (S i).card := by
  exact by_slices h hin hx hs hi (slices h hin hx hw hf hs hl hc
    (show 0 < (P i).natDegree by omega)) hB hC hd

end BeyondBox.Curves
