module

public import BeyondBox.CrossModuli.Balanced

/-!
# Triple ranges and the resonance hypothesis
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

abbrev Sides (A B : ℤ) := Label A B → ℝ

def scales (s : Scale) (u : Sides A B) : Slot A B → ℝ
  | none => s.J
  | some i => u i

structure Aligned (s : Scale) (u : Sides A B) : Prop where
  product : ∏ i, u i = s.R
  positive : ∀ i, 0 < u i
  balanced : 2 ≤ factorCount A B → ∀ i, 2*u i ≤ s.R^(0.55:ℝ)

variable {s : Scale} {u : Sides A B} {L : ℕ} {x : Choice A B}

theorem Aligned.prod (h : Aligned s u) : ∏ i, scales s u i = s.J * s.R := by
  rw [Fintype.prod_option,← h.product]
  rfl

theorem Aligned.all_pos (h : Aligned s u) : ∀ i, 0 < scales s u i := by
  have ht := zero_lt_one.trans_le s.start
  rintro (_|i)
  · exact (by positivity : 0 < s.t^2).trans_le s.j
  · exact h.positive i

theorem bounds (hx : x ∈ survivors L (scales s u)) (i) :
    scales s u i ≤ (x i:ℝ) ∧ (x i:ℝ) < 2*scales s u i :=
  (mem_dyad.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).2

theorem lower (hu : Aligned s u) (hx : x ∈ survivors L (scales s u)) :
    s.R ≤ (modulus x:ℝ) := by
  rw [modulus,Nat.cast_prod,← hu.product]
  exact prod_le_prod₀ (fun i _ => (hu.positive i).le) (fun i _ => (bounds hx (some i)).1)

include hd in
theorem upper (hu : Aligned s u) (hx : x ∈ survivors L (scales s u)) :
    (modulus x:ℝ) < 8 * s.R := by
  rw [modulus,Nat.cast_prod]
  let i₀ : Label A B := ⟨0,factors_pos A B⟩
  have h : ∏ i, (x (some i):ℝ) < ∏ i, 2*u i := by
    refine prod_lt_prod_of_nonempty₀ ?_ (fun i _ => (bounds hx (some i)).2)
      ⟨i₀,mem_univ _⟩
    exact fun i _ => (hu.positive i).trans_le (bounds hx (some i)).1
  rw [prod_mul_distrib,hu.product,prod_const,card_univ,Fintype.card_fin] at h
  have hr : 0 < s.R := hu.product ▸ prod_pos fun i _ => hu.positive i
  exact h.trans_le (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (degree_cap hd)).trans (by norm_num)) hr.le)

include hd in
theorem good_triple (ht : 1 < s.t) (hL : Large A B L) (hu : Aligned s u)
    (hx : x ∈ survivors L (scales s u)) {r} (hr : r ∈ seeds x) :
    Good A B (primorial L) s (triple x r) := by
  have h := eligible hx
  have hq := lower hu hx
  obtain ⟨hθ,hroot⟩ := root_info hd hL h hr
  refine ⟨(bounds hx none).1,(bounds hx none).2,hq,upper hd hu hx,h.split.2.1,h.split.2.2,
    h.split.1,h.away,hθ,?_,?_,?_⟩
  · simpa [triple,binary,TwistRootBounds.f] using hroot
  · exact balanced hd hL h hr s ht hq
      (fun hn i => (bounds hx (some i)).2.le.trans (hu.balanced hn i))
  · have hi := h.independent.2
    rw [primes,joint] at hi
    exact hi

end BeyondBox.CrossModuli
