module

public import BeyondBox.Diagnostics.Orders

/-!
# A large subset obstruction at full volume
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Diagnostics

/-- The two short conductors are both H, while the total volume H³ equals
the modulus. For H = p^(2h) the lower loss is therefore at least p^(2h)/4. -/
def frequencies (H : ℕ) : Fin 3 → ZMod (H^3) := ![H^2, H^2, 1]

theorem orders {H : ℕ} [NeZero (H^3)] (h : 1 < H) :
    addOrderOf (frequencies H 0) = H ∧
    addOrderOf (frequencies H 1) = H ∧
    addOrderOf (frequencies H 2) = H^3 :=
  ⟨small_conductor h,small_conductor h,conductor_unit isUnit_one⟩

theorem large_loss {H : ℕ} [NeZero (H^3)] (h : 1 < H) (ht : H ≤ 2*H.totient) :
    (H:ℝ)/4 * weightMass (fun _ : Fin 3 => support H) (fun _ _ => 1) ≤
      mixed (fun _ => support H) (fun i => reciprocal (frequencies H i)) (fun _ _ => 1) := by
  have hs : (support H).Nonempty := card_pos.mp (by rw [size_support];omega)
  have hrec := reciprocal_lower (fun _ => support H) (frequencies H) (fun _ _ hx => is_unit hx)
    (fun _ => hs) {0,1}
  have he : ({0,1} : Finset (Fin 3)).lcm (fun i => addOrderOf (frequencies H i)) = H := by
    rw [lcm_insert,lcm_singleton,(orders h).1,(orders h).2.1]
    simp
  rw [he,prod_insert (by decide),prod_singleton,size_support] at hrec
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (H:ℝ) ≤ 2*(H.totient:ℝ) := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hrec
  · nlinarith [mul_self_le_mul_self hp.le h₁]
  · unfold weightMass mass
    positivity

theorem prime_power_loss {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    [NeZero ((p^(2*h))^3)] :
    let H := p^(2*h)
    (H:ℝ)/4 * weightMass (fun _ : Fin 3 => support H) (fun _ _ => 1) ≤
      mixed (fun _ => support H) (fun i => reciprocal (frequencies H i)) (fun _ _ => 1) :=
  large_loss (one_lt_pow₀ hp.one_lt (by omega)) (two_totient hp (by omega))

end BeyondBox.Diagnostics
