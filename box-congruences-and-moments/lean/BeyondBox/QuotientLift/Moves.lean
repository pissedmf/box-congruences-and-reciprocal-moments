module

public import BeyondBox.QuotientLift.RootSystem

/-!
# Reading ramification and Frobenius directly from roots
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Polynomial

/-- An element moves at least one geometric root. This condition is
intrinsic and makes no choice of numbering of the roots. -/
def Moves (p : Qbar[X]) (s : ΓQ) : Prop := ∃ x, p.eval x = 0 ∧ s x ≠ x

namespace RootSystem

variable {p : Qbar[X]} {R : RootSystem p} {H : Subgroup ΓQ} {ρ : H →* FivePerm}
variable (act : ∀ (σ : H) i, σ.val (R.r i) = R.r (ρ σ i))

include act

lemma trivial_iff (σ : H) : ρ σ = 1 ↔ ¬ Moves p σ.val := by
  constructor
  · rintro h ⟨x,hx,hn⟩
    obtain ⟨i,rfl⟩ := (R.roots x).mp hx
    exact hn ((act σ i).trans (by rw [h,Perm.one_apply]))
  · intro h
    apply Equiv.ext
    intro i
    apply R.injective
    rw [← act,Perm.one_apply]
    by_contra hh
    exact h ⟨_,(R.roots _).mpr ⟨i,rfl⟩,hh⟩

lemma moves_iff (σ : H) : Moves p σ.val ↔ ρ σ ≠ 1 := by
  rw [Ne,trivial_iff act,not_not]

lemma trivial_power (σ : H) (n : ℕ) : ρ σ ^ n = 1 ↔ ¬ Moves p (σ.val ^ n) := by
  rw [← _root_.map_pow, trivial_iff act, Subgroup.coe_pow]

lemma prime_order {σ : H} {n : ℕ} (hp : n.Prime)
    (h₁ : Moves p σ.val) (h₂ : ¬ Moves p (σ.val ^ n)) : orderOf (ρ σ) = n := by
  have h := orderOf_dvd_iff_pow_eq_one.mpr ((trivial_power act σ n).mpr h₂)
  exact ((Nat.dvd_prime hp).mp h).resolve_left fun h' ↦
    (trivial_iff act σ).mp (orderOf_eq_one_iff.mp h') h₁

end RootSystem
end BeyondBox.QuotientLift
