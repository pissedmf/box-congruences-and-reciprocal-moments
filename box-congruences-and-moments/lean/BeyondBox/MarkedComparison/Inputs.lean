module

public import BeyondBox.MarkedComparison.EulerFinish
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import BeyondBox.MarkedComparison.Chart

/-!
# Quantitative hypotheses for one marked chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def mangoldt (s : ℤ) (n : ℕ) := ArithmeticFunction.vonMangoldt (shift s n).toNat

def amplitude (w X : ℕ) (s : ℤ) := log ((X + s.natAbs : ℕ) : ℝ) + 2 * cramer (small w)

theorem amplitude_nonneg (w X : ℕ) (s : ℤ) : 0 ≤ amplitude w X s :=
  add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by norm_num) (cramer_nonneg small_prime))

theorem mangoldt_le {X n : ℕ} (hn : n ≤ X) (s : ℤ) :
    |mangoldt s n| ≤ log ((X + s.natAbs : ℕ) : ℝ) := by
  unfold mangoldt
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  by_cases h : (shift s n).toNat = 0
  · rw [h,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  · have hp : 0 < (shift s n).toNat := Nat.pos_of_ne_zero h
    have hx : (shift s n).toNat ≤ X + s.natAbs := by unfold shift; omega
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hx)

theorem sift_mem (w n : ℕ) (s : ℤ) : sift (small w) s n ∈ Set.Icc (0:ℝ) (cramer (small w)) := by
  unfold sift
  split
  · exact ⟨cramer_nonneg small_prime, le_rfl⟩
  · exact ⟨le_rfl,cramer_nonneg small_prime⟩

theorem mangoldt_sift_le {X n : ℕ} (hn : n ≤ X) (w : ℕ) (s : ℤ) :
    |mangoldt s n - sift (small w) s n| ≤ amplitude w X s := by
  refine (abs_sub _ _).trans (add_le_add (mangoldt_le hn _) ?_)
  rw [abs_of_nonneg (sift_mem w n s).1]
  exact (sift_mem w n s).2.trans (by nlinarith [cramer_nonneg (small_prime (w := w))])

theorem displacement_mono {m n : ℕ} (w : ℕ) (hm : 0 < m) (h : m ≤ n) :
    displacement w m ≤ displacement w n := by
  unfold displacement
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (by positivity)
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h))
    (Real.log_nonneg (by norm_num))

theorem mangoldt_weight_le {X n w : ℕ} {s : ℤ} (hn : n ≤ X) (hn₀ : 0 < n)
    (hs : 0 < s.natAbs) (hw : 1 ≤ w) (hδ : displacement w (X*s.natAbs) ≤ 1/2) :
    |mangoldt s n - integerWeight s n| ≤ amplitude w X s := by
  refine (abs_sub _ _).trans (add_le_add (mangoldt_le hn _) ?_)
  have hm := model_mem (small_prime (w := w)) s n
  have hd := (displacement_mono w (Nat.mul_pos hn₀ hs) (Nat.mul_le_mul_right _ hn)).trans hδ
  have he := tail_bound hw (Nat.mul_pos hn₀ hs) hd
  have hb := cramer_nonneg (small_prime (w := w))
  rw [abs_le] at he ⊢
  constructor <;> nlinarith [hm.1,hm.2]

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ ζ γ : Type*} [Fintype ι] [Fintype κ]

def primeGap (s : ℤ) (w : ℕ) (n : ℕ) := mangoldt s n - sift (small w) s n

def restricted (s : ℤ) (w : ℕ) (U : Finset ℝ) (n : ℕ) : ℝ :=
  if ∃ x ∈ U, dyadic s x n then primeGap s w n else 0

/-- The unconditional finite reduction needs the prime part of Hughes on
each member of one common dyadic cover. -/
theorem hughes_cover {A : Finset (ι → ℕ)} {H : Finset ℕ} {U : Finset ℝ}
    {s : ℤ} {w : ℕ} {E : ℝ → ℝ}
    (hd : ∀ n, ∀ x ∈ U, ∀ y ∈ U, dyadic s x n → dyadic s y n → x = y)
    (hh : ∀ x ∈ U, Hughes H A (windowGap s x (primeGap s w)) (E x)) :
    Hughes H A (fun h p => restricted s w U ((∏ i, p i)*h)) (∑ x ∈ U, E x) := by
  refine Hughes.dyadic_sum (s := s) (x := id) ?_ ?_
  · intro x hx
    have he : windowGap (ι := ι) s (id x) (restricted s w U) = windowGap s x (primeGap s w) := by
      funext h p
      by_cases hs : dyadic s x ((∏ i, p i)*h)
      · simp [windowGap, restricted, hs, show ∃ y ∈ U, dyadic s y ((∏ i, p i)*h) from ⟨x,hx,hs⟩]
      · simp [windowGap,hs]
    rw [he]
    exact hh x hx
  · intro h _ p _ hn
    unfold restricted at hn
    split_ifs at hn with he
    · obtain ⟨x,hx,hx'⟩ := he
      exact ⟨x,⟨hx,hx'⟩,fun y hy => hd _ _ hy.1 _ hx hy.2 hx'⟩
    · exact (hn rfl).elim

namespace Chart

/-- Inputs for one fixed tag. The only cancellation assumptions are Hughes
for each unrestricted prime phase and the progression estimates in Division. -/
structure Inputs (T : Chart ι κ ζ γ) (s : ℤ) (X w : ℕ) where
  order : ℕ
  cells : ℝ
  trunc : ℝ
  bvUnit : ℝ
  shifts : Finset ℝ
  err : ℝ → ℝ
  hF : 0 ≤ cells
  hA : 0 < trunc
  hU : 0 ≤ bvUnit
  hC : ∀ z ∈ T.Z, ((T.C z).card : ℝ) ≤ cells
  hX : ∀ p ∈ T.multipliers, ∏ i, p i ≤ X
  hc : ∀ z ∈ T.Z, ∀ c ∈ T.C z, T.R z c * T.g z ≤ X
  dyadicUpper : ∀ n, ∀ x ∈ shifts, dyadic s x n → n ≤ X
  dyadicDisjoint : ∀ n, ∀ x ∈ shifts, ∀ y ∈ shifts, dyadic s x n → dyadic s y n → x = y
  cover : ∀ z ∈ T.Z, ∀ c ∈ T.C z, ∀ p ∈ T.values z c, ∃ x ∈ shifts, dyadic s x (T.total z p)
  hughes : ∀ x ∈ shifts, Hughes T.H T.multipliers (windowGap s x (primeGap s w)) (err x)
  subdivision : Division (T.P none) ℕ s X w order bvUnit

namespace Inputs

variable {T : Chart ι κ ζ γ} {s : ℤ} {X w : ℕ} (I : T.Inputs s X w)

def cost := T.firstCost X I.cells (amplitude w X s) (∑ x ∈ I.shifts, I.err x) I.trunc +
  T.secondCost s w I.order X I.subdivision.pieces.card I.cells I.bvUnit

theorem bound (hX : 0 < X) (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2) :
    T.discrepancy (fun n => mangoldt s n - integerWeight s n) ≤ I.cost := by
  refine T.compare I.hA (amplitude_nonneg w X s) I.hF I.hU I.hC I.hX I.hc ?_ ?_
    (hughes_cover I.dyadicDisjoint I.hughes) ?_ hX hs hsw hδ I.subdivision
  · intro n
    unfold restricted
    split_ifs with h
    · obtain ⟨x,hx,hd⟩ := h
      exact mangoldt_sift_le (I.dyadicUpper n x hx hd) _ _
    · rw [abs_zero]
      exact amplitude_nonneg _ _ _
  · intro n hn
    exact ite_eq_right fun ⟨x,hx,hd⟩ => hn.not_ge (I.dyadicUpper n x hx hd)
  · intro z hz c hc p hp
    exact ite_eq_left (I.cover z hz c hc p hp)

end Inputs
end Chart

end BeyondBox.MarkedComparison
