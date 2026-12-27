module

public import BeyondBox.TwistKummer.Component
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Finiteness of the actual sets cut out by the coordinate heights
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {f : ℚ → ℚ} {I : Type*}

/-- Bounded naive height gives a finite set of rational directions,
using both signs of the numerator and positive denominators. -/
theorem rational_box (b : ℝ) :
    ∃ S : Finset ℚ, ∀ x, log (naive x) ≤ b → x ∈ S := by
  obtain ⟨N, hn⟩ := exists_nat_gt (exp b)
  let U := (Icc (-(N:ℤ)) (N:ℤ)) ×ˢ range (N+1)
  refine ⟨U.image (fun p ↦ (p.1:ℚ) / (p.2:ℚ)), ?_⟩
  intro x hx
  refine mem_image.mpr ⟨(x.num, x.den), ?_, Rat.num_div_den x⟩
  have hx' := ((log_le_iff_le_exp (zero_lt_one.trans_le (one_le_naive x))).mp hx).trans hn.le
  obtain ⟨ha, hb⟩ := max_le_iff.mp hx'
  have hnum : |x.num| ≤ (N:ℤ) := by exact_mod_cast ha
  have hden : x.den ≤ N := by exact_mod_cast hb
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hnum), mem_range.mpr (Nat.lt_succ_of_le hden)⟩

def Points.signs (P : Points f I) (i : Option I) : Bool := decide (0 < P.y i)

theorem Points.of_x_signs (P Q : Points f I) (hx : P.x = Q.x) (hs : P.signs = Q.signs) :
    P = Q := by
  have hd := P.same_twist Q (i := none) (j := none) (congrFun hx none)
  refine Points.ext hd hx ?_
  funext i
  have he : P.y i ^ 2 = Q.y i ^ 2 := by
    apply mul_left_cancel₀ P.d_ne
    rw [P.on_twist, hx, hd, Q.on_twist]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  have ht : decide (0 < P.y i) = decide (0 < Q.y i) := congrFun hs i
  rcases lt_or_gt_of_ne (P.nz i) with hp | hp
  · have hq : 0 < Q.y i := by linarith
    exact (hp.not_ge (of_decide_eq_true (ht.trans (decide_eq_true hq))).le).elim
  · have hq : 0 < Q.y i := of_decide_eq_true (ht.symm.trans (decide_eq_true hp))
    linarith

theorem finite_within [Fintype I] (b : ℝ) :
    {p : Points f I | Within b p}.Finite := by
  obtain ⟨S, hs⟩ := rational_box b
  let T := Fintype.piFinset (fun _ : Option I ↦ S) ×ˢ (univ : Finset (Option I → Bool))
  let code (p : Points f I) := (p.x, p.signs)
  have hi : Function.Injective code :=
    fun p q h ↦ p.of_x_signs q (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine Set.Finite.of_finite_image ?_ hi.injOn
  refine T.finite_toSet.subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hs _ (hp i), mem_univ _⟩

end BeyondBox.TwistKummer
