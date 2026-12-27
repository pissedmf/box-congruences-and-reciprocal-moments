module

public import BeyondBox.MarkedComparison.Full
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# Joint retention of valuations and Liouville signs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open ArithmeticFunction

variable {ι κ γ β τ : Type*} [Fintype ι] {S : Search κ} {Ω : Finset (κ → ℕ)}

private theorem sign_prod (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    liouville (∏ i, p i) = (-1 : ℤ) ^ Fintype.card ι := by
  have h (T : Finset ι) : liouville (∏ i ∈ T, p i) = (-1 : ℤ) ^ T.card := by
    induction T using Finset.induction_on with
    | empty => simp [liouville_apply_one]
    | @insert i T hi ih =>
      rw [prod_insert hi, card_insert_of_notMem hi, liouville_apply_mul, ih,
        liouville_apply (hp i).ne_zero, cardFactors_apply_prime (hp i), pow_one, pow_succ, mul_comm]
  exact h univ

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

theorem sign_retained {x x' : κ → ℕ} (h : A.matched x x') (i : κ) :
    liouville (x i) = liouville (x' i) := by
  rcases h with rfl | ⟨u,_,y,_,c,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  · rfl
  · have hf (z : Option ι → ℕ) (hz : z ∈ Fintype.piFinset (A.label u).bands) :=
      sign_prod z (fun j => (A.label u).separated.prime j _ (Fintype.mem_piFinset.mp hz j))
    by_cases he : i = S.coord (A.tag u).1
    · simp only [he, restore_self, liouville_apply_mul, hf p (mem_filter.mp hp).1,
        hf q (mem_filter.mp hq).1]
    · simp [restore,he]

theorem valuation_retained {x x' : κ → ℕ} {w r : ℕ} (h : A.matched x x')
    (hw : A.above w) (hr : r.Prime) (hrw : r ≤ w) (i : κ) :
    (x i).factorization r = (x' i).factorization r := by
  rcases h with rfl | ⟨u,hu,y,_,c,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  · rfl
  · have hf (z : Option ι → ℕ) (hz : z ∈ Fintype.piFinset (A.label u).bands) :
        ((∏ j, z j) * y i).factorization r = (y i).factorization r := by
      have hn : ¬ r ∣ ∏ j, z j := by
        rw [(A.label u).separated.prime_in_prod hz hr]
        rintro ⟨j,hj⟩
        exact (hw u hu j _ (Fintype.mem_piFinset.mp hz j)).not_ge (hj ▸ hrw)
      by_cases he : y i = 0
      · simp [he]
      · rw [Nat.factorization_mul (by rintro h; exact hn (h.symm ▸ dvd_zero _)) he,
          add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
    by_cases he : i = S.coord (A.tag u).1
    · simp only [restore, ite_eq_left he]
      exact (hf p (mem_filter.mp hp).1).trans (hf q (mem_filter.mp hq).1).symm
    · simp [restore,he]

end Atlas

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

def narrow (ε : ℝ) :=
  ∀ u ∈ A.index, ∀ y ∈ (A.label u).rows Ω, ∀ c ∈ (A.cut u).cells y,
    (((A.cut u).hi y c : ℕ) : ℝ) ≤ (1 + ε) * (((A.cut u).lo y c : ℝ) + 1)

theorem matched_symm {x x' : κ → ℕ} (h : A.matched x x') : A.matched x' x := by
  rcases h with h | ⟨u,hu,y,hy,c,hc,hx,hx'⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨u,hu,y,hy,c,hc,hx',hx⟩

theorem matched_le {x x' : κ → ℕ} {ε : ℝ} (h : A.matched x x')
    (hε : 0 ≤ ε) (hw : A.narrow ε) (i : κ) : (x i : ℝ) ≤ (1 + ε) * x' i := by
  have he : 1 ≤ 1 + ε := le_add_of_nonneg_right hε
  rcases h with rfl | ⟨u,hu,y,hy,c,hc,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  · exact le_mul_of_one_le_left (by positivity) he
  · by_cases hi : i = S.coord (A.tag u).1
    · have hp' : (↑(∏ j, p j) : ℝ) ≤ (A.cut u).hi y c := by exact_mod_cast (mem_filter.mp hp).2.2
      have hq' : ((A.cut u).lo y c : ℝ) + 1 ≤ (↑(∏ j, q j) : ℝ) :=
        by exact_mod_cast (mem_filter.mp hq).2.1
      have hv := hp'.trans ((hw u hu y hy c hc).trans
        (mul_le_mul_of_nonneg_left hq' (by positivity)))
      simp only [restore, ite_eq_left hi, Nat.cast_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    · simp only [restore, ite_eq_right hi]
      exact le_mul_of_one_le_left (by positivity) he

theorem matched_ratio {x x' : κ → ℕ} {ε : ℝ} (h : A.matched x x')
    (hε : 0 ≤ ε) (hw : A.narrow ε) (i : κ) (hp : 0 < x' i) :
    |(x i : ℝ) / x' i - 1| ≤ ε := by
  have hu := A.matched_le h hε hw i
  have hl := A.matched_le (A.matched_symm h) hε hw i
  have hp' : (0:ℝ) < x' i := by exact_mod_cast hp
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp', div_le_iff₀ hp']
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl hε, mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) (x i))]
  · linarith

end Atlas

end BeyondBox.MarkedComparison
