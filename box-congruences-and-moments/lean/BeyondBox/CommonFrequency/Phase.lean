module

public import BeyondBox.CommonFrequency.Aggregate
public import BeyondBox.CommonFrequency.Intervals
public import BeyondBox.CommonFrequency.Period

/-!
# The reduced modulus forced by a single common frequency
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q U M : ℕ} {D : ℝ}

/-- A common loss for divisor counts and harmonic factors. -/
structure Loss (q : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  divs : ∀ n ≤ 10*q*q+1, (n.divisors.card : ℝ) ≤ D
  logs : ∀ n ≤ 10*q*q+1, fee n ≤ D

theorem Loss.nn (h : Loss q D) : 0 ≤ D := zero_le_one.trans h.one

theorem loss_room (q : ℕ) : q+1 ≤ 10*q*q+1 := by
  rcases Nat.eq_zero_or_pos q with h|h
  · simp [h]
  nlinarith [Nat.le_mul_of_pos_right q h]

theorem Loss.small (h : Loss q D) {n : ℕ} (hn : n ≤ q) : (n.divisors.card : ℝ) ≤ D :=
  h.divs _ (hn.trans ((Nat.le_succ _).trans (loss_room q)))

theorem Loss.harmonic (h : Loss q D) {n : ℕ} (hn : n ≤ q) : height n ≤ D :=
  le_trans (le_add_of_nonneg_left zero_le_one) (h.logs n (hn.trans ((Nat.le_succ _).trans (loss_room q))))

theorem phase_eq {z : ℕ} {p : ℕ × ℕ} (hp : p ∈ sites Q z 0 U M) :
    point Q z p * ((z+p.2 : ℕ) : ZMod Q) = p.1 := by
  have hc := (mem_filter.mp (mem_product.mp hp).2).2
  rw [point,mul_assoc,mul_comm _ ((↑(z+p.2) : ZMod Q)),
    ZMod.coe_mul_inv_eq_one _ hc,mul_one]

variable [NeZero Q]

theorem phase_collision (k : ℕ) (z : ℕ) (i : ℕ × ℕ) (hi : i ∈ sites Q z 0 U M)
    (j : ℕ × ℕ) (hj : j ∈ sites Q z 0 U M)
    (he : invPhase Q z k i = invPhase Q z k j) :
    (i.1 : ZMod (Q/Q.gcd k)) * (z + (j.2 : ZMod (Q/Q.gcd k))) =
      (j.1 : ZMod (Q/Q.gcd k)) * (z + (i.2 : ZMod (Q/Q.gcd k))) := by
  have hx : k*(i.1*(z+j.2)) ≡ k*(j.1*(z+i.2)) [MOD Q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul]
    rw [← phase_eq hi,← phase_eq hj]
    unfold invPhase at he
    rw [neg_mul,neg_mul,neg_inj] at he
    linear_combination (↑(z+i.2) : ZMod Q) * (↑(z+j.2) : ZMod Q) * he
  have ht := hx.cancel_left_div_gcd (NeZero.pos Q)
  rw [← ZMod.natCast_eq_natCast_iff] at ht
  simpa only [Nat.cast_mul,Nat.cast_add] using ht

theorem upper_collisions (hd : Loss q D) (hM : M ≤ q) (hu : M ≤ U)
    (hprod : U*M ≤ 2*Q) (k z : ℕ) :
    collisions (sites Q z 0 U M) (invPhase Q z k) (fun _ => 1) ≤
      20 * D * U * M * (Q.gcd k : ℝ) := by
  let T := Q / Q.gcd k
  have hq := NeZero.pos Q
  have hdv := Nat.gcd_dvd_left Q k
  have hg := Nat.pos_of_dvd_of_pos hdv hq
  have ht : 0 < T := Nat.div_pos (Nat.le_of_dvd hq hdv) hg
  have : NeZero T := ⟨ht.ne'⟩
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have ha : U*(M : ℝ) ≤ 2 * (Q.gcd k : ℝ) * T := by
    exact_mod_cast (show U*M ≤ 2 * Q.gcd k * T by
      unfold T; rw [mul_assoc,Nat.mul_div_cancel' hdv]; exact hprod)
  have hb : 1 ≤ (Q.gcd k : ℝ) := by exact_mod_cast hg
  have hd' := hd.nn
  refine (translated_collisions (z : ZMod T) (sites Q z 0 U M) _
    (sites_bound _ _ _ _) (phase_collision k z) hu
    (fun j hj => hd.small ((mem_Icc.mp hj).2.trans hM))).trans ?_
  have hc : (2 * U + 4 * U ^ 2 * M / (T : ℝ)) ≤ 10 * U * (Q.gcd k : ℝ) := by
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg U),
      mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ U*T by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hd')
    (show (0 : ℝ) ≤ 2 * M by positivity)).trans_eq (by ring)

end BeyondBox.CommonFrequency
