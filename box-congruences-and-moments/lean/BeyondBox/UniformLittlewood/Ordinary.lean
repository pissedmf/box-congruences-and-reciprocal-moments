module

public import BeyondBox.UniformLittlewood.SingletonBands

/-!
# C10. Positive uniform limsup with zero ordinary mixed infimum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

open Filter

/-- The ordinary mixed infimum places the denominator inside each cost. -/
def ordinaryInf (S : Set ℕ) (x : ℝ) : ℝ :=
  ⨅ m : {n : ℕ // 0 < n}, ((m:ℕ):ℝ) * weight S m * ‖((↑(m:ℕ)*x:ℝ):UnitAddCircle)‖

theorem ordinary_nonneg (S : Set ℕ) (x : ℝ) : 0 ≤ ordinaryInf S x :=
  Real.iInf_nonneg fun _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) weight_nonneg)
    (norm_nonneg _)

namespace Singleton

def root : Node plan := ⟨0,0,∅,le_rfl,by simp [rejected]⟩

def zeros : Input := ⟨0,le_rfl,zero_lt_one⟩

theorem tail_zeros (n : ℕ) : tailDigit n zeros = zeros := by
  apply Subtype.ext
  simp [tailDigit,digit,zeros]

def atNode (i : ℕ) : Node plan := (advance^[i] (root,zeros)).1

theorem path_eq (i : ℕ) : advance^[i] (root,zeros) = (atNode i,zeros) := by
  refine Prod.ext rfl ?_
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change tailDigit (atNode i).radix (advance^[i] (root,zeros)).2 = zeros
    rw [ih,tail_zeros]

theorem atNode_succ (i : ℕ) : atNode (i+1) = (atNode i).next zeros := by
  change (advance^[i+1] (root,zeros)).1 = _
  simp only [Function.iterate_succ_apply',path_eq i,advance]

theorem depth (i : ℕ) : (atNode i).n = 16*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atNode_succ]
    change (atNode i).n + 16 = _
    omega

theorem origin_next (i : ℕ) : (atNode (i+1)).z =
    2^16 * (atNode i).z + alternate (atNode i).allowed 0 := by
  rw [atNode_succ]
  change 2^16 * (atNode i).z +
    alternate (atNode i).allowed (digit (atNode i).radix zeros) = _
  rw [show digit (atNode i).radix zeros = 0 by simp [digit,zeros]]

theorem origin_nat (i : ℕ) : ∃ z : ℕ, (atNode i).z = z := by
  induction i with
  | zero => exact ⟨0,by change (0:ℝ) = ↑(0:ℕ); simp⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2^16*z + alternate (atNode i).allowed 0,?_⟩
    have hcast (d : ℕ) : (2:ℝ)^16 * z + d = ↑((2:ℕ)^16*z+d) := by
      norm_num
    rw [origin_next,hz]
    exact hcast _

private theorem alternate_zero {T : Finset ℕ} (h : 0 ∈ T) : alternate T 0 = 0 := by
  have ht := card_pos.mpr (show T.Nonempty from ⟨_,h⟩)
  rw [alternate,dite_eq_left (by omega)]
  change T.orderEmbOfFin rfl ⟨0,ht⟩ = 0
  rw [orderEmbOfFin_zero]
  exact Nat.eq_zero_of_le_zero (min'_le _ _ h)

theorem free_digit {j i : ℕ} (hl : 2*3^j+16 < 16*i) (hu : 16*(i+1) ≤ 3^(j+1)) :
    (atNode (i+1)).z = 2^16*(atNode i).z := by
  have hp : (atNode i).T = ∅ := by
    cases i with
    | zero => omega
    | succ i =>
      rw [atNode_succ]
      change window danger (atNode i).n 16 = ∅
      rw [depth]
      exact free_window j _ (by omega) (by omega)
  have hc : window danger (atNode i).n 16 = ∅ := by
    rw [depth]
    exact free_window j _ (by omega) (by omega)
  have ha : 0 ∈ (atNode i).allowed := by
    change 0 ∈ survivors danger (atNode i).n 16 16 (atNode i).z (atNode i).T
    unfold survivors
    rw [hp,hc]
    simp [heavy,rejected]
  rw [origin_next,alternate_zero ha, Nat.cast_zero,add_zero]

theorem free_run {j i : ℕ} (m : ℕ) (hl : 2*3^j+16 < 16*i)
    (hu : 16*(i+m) ≤ 3^(j+1)) :
    (atNode (i+m)).z = 2^(16*m)*(atNode i).z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,free_digit (j := j) (by omega) (by omega), ih (by omega),
      show 16*(m+1) = 16 + 16*m by omega, pow_add,mul_assoc]

theorem ordinary_le_power (x : ℝ) (n : ℕ) :
    ordinaryInf {2} x ≤ ‖(((2:ℝ)^n*x:ℝ):UnitAddCircle)‖ := by
  let f := fun m : {k : ℕ // 0 < k} =>
    ((m:ℕ):ℝ) * weight {2} m * ‖((↑(m:ℕ)*x:ℝ):UnitAddCircle)‖
  have hm : 0 < (2:ℕ)^n := by positivity
  let m : {k : ℕ // 0 < k} := ⟨2^n,hm⟩
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) weight_nonneg) (norm_nonneg _)
  refine (ciInf_le hb m).trans_eq ?_
  change (↑((2:ℕ)^n):ℝ) * weight {2} (2^n) * ‖((↑((2:ℕ)^n)*x:ℝ):UnitAddCircle)‖ = _
  rw [weight_eq_inv hm (power_supported n),mul_inv_cancel₀ (by positivity),one_mul,
    Nat.cast_pow,Nat.cast_ofNat]

theorem free_approx {x : ℝ} (hx : Follows root zeros x) (m : ℕ) :
    ordinaryInf {2} x ≤ (1/2)^m := by
  let j := 32+16*m
  have hj : 32+16*m < 3^j := Nat.lt_pow_self (by decide)
  let i := (2*3^j)/16 + 2
  have hl : 2*3^j+16 < 16*i := by unfold i; omega
  have hu : 16*(i+m) ≤ 3^(j+1) := by unfold i; rw [pow_succ]; omega
  obtain ⟨z,hz⟩ := origin_nat i
  have hc : x ∈ (atNode (i+m)).cell := hx (i+m)
  change x ∈ tile (atNode (i+m)).n (atNode (i+m)).z at hc
  obtain ⟨h₁,h₂⟩ := hc
  rw [depth,free_run m hl hu,hz,show 16*(i+m) = 16*m + 16*i by omega,pow_add] at h₁ h₂
  refine (ordinary_le_power x (16*i)).trans ?_
  rw [UnitAddCircle.norm_eq]
  refine (round_le _ (z:ℤ)).trans ?_
  rw [Int.cast_natCast]
  refine le_trans (b := (1/2:ℝ)^(16*m)) ?_
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity), ← abs_of_pos
    (by positivity : (0:ℝ) < 2^(16*m)), ← abs_mul,abs_le]
  constructor <;> linarith

end Singleton

/-- A positive limsup in the uniform problem does not imply a positive ordinary
infimum, even when the allowed set consists of the single prime two. -/
theorem distinct_quantifiers :
    ∃ x : ℝ, 0 < limsup (fun Q : ℝ => U {2} Q x 0) atTop ∧ ordinaryInf {2} x = 0 := by
  obtain ⟨x,hx⟩ := follows_exists Singleton.root Singleton.zeros
  refine ⟨x,Singleton.limsup_pos (fun k => hx.misses k (Nat.zero_le _)),
    le_antisymm ?_ (ordinary_nonneg _ _)⟩
  by_contra! h
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1:ℝ)/2 < 1)
  exact hm.not_ge (Singleton.free_approx hx m)

end BeyondBox.UniformLittlewood
