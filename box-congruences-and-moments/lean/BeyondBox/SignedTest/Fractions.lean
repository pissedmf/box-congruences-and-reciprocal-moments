module

public import BeyondBox.SignedTest.Base

/-!
# The nearby family in numerator and denominator coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open SparseSieve

/-- Store each fraction by its integral numerator and natural denominator. -/
def fraction (q : ℕ) (a σ : ℤ) (p : ℤ × ℤ) : ℤ × ℕ :=
  (num q a σ p,den p)

def nearby (U L : ℝ) (q : ℕ) (a σ : ℤ) : Finset (ℤ × ℕ) :=
  (family U L q (-σ*a)).image (fraction q a σ)

variable {q Q : ℕ} {a A σ : ℤ} {U L : ℝ} {p : ℤ × ℤ}

theorem displacement (hσ : σ = 1 ∨ σ = -1) (hU : 0 ≤ U)
    (h : p ∈ pairs U L q (-σ*a)) :
    -σ*(a*(den p:ℤ)-num q a σ p*q) = p.2 := by
  rw [den_eq hU h,mul_comm (num q a σ p),lift_identity hσ h]
  rcases hσ with rfl|rfl <;> ring

/-- Membership in the image is precisely the pair of coprimalities,
the signed displacement inequality, the denominator interval and the
quarter-power roughness condition. -/
theorem mem_nearby (hσ : σ = 1 ∨ σ = -1) (hU : 0 ≤ U) (hq : 0 < q) :
    (A,Q) ∈ nearby U L q a σ ↔
    U < (Q:ℝ) ∧ (Q:ℝ) ≤ 2*U ∧
    0 < -σ*(a*(Q:ℤ)-A*q) ∧ ((-σ*(a*(Q:ℤ)-A*q):ℤ):ℝ) ≤ L ∧
    IsCoprime (Q:ℤ) (q:ℤ) ∧ IsCoprime A (Q:ℤ) ∧
    rough ((size U L q)^((1:ℝ)/4)) Q := by
  rw [nearby,mem_image]
  constructor
  · rintro ⟨p,hp,he⟩
    rw [fraction,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨h,hr,hc⟩ := mem_family.mp hp
    obtain ⟨h₁,h₂⟩ := den_range hU h
    obtain ⟨_,_,hm,hl,_⟩ := mem_pairs.mp h
    obtain ⟨h₃,h₄⟩ := (coprime_iff hσ h).mp hc
    rw [displacement hσ hU h]
    refine ⟨h₁,h₂,by exact_mod_cast hm,hl,?_,?_,hr⟩
    · rw [den_eq hU h]; exact h₃.symm
    · rw [den_eq hU h]; exact h₄
  rintro ⟨h₁,h₂,hm,hl,h₃,h₄,hr⟩
  let m : ℤ := -σ*(a*(Q:ℤ)-A*q)
  let p : ℤ × ℤ := (Q,m)
  have hc : -σ*a*(Q:ℤ) ≡ m [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨σ*A,by unfold m; ring⟩
  have hp : p ∈ pairs U L q (-σ*a) := by
    apply mem_pairs.mpr
    exact ⟨by simpa [p] using h₁,by simpa [p] using h₂,
      Int.cast_pos.mpr hm,hl,hc⟩
  have hA : num q a σ p = A := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
    rw [lift_identity hσ hp]
    dsimp [p,m]
    rcases hσ with rfl|rfl <;> ring
  have hQ : den p = Q := by simp [p,den]
  refine ⟨p,mem_family.mpr ⟨hp,by rwa [hQ],(coprime_iff hσ hp).mpr ?_⟩,?_⟩
  · rw [hA]; exact ⟨h₃.symm,h₄⟩
  · exact Prod.ext hA hQ

theorem fraction_injective (hU : 0 ≤ U) (hl : L < q) :
    Set.InjOn (fraction q a σ) (family U L q (-σ*a)) := by
  intro x hx y hy he
  exact distinct_den hU hl (mem_family.mp hx).1 (mem_family.mp hy).1 (congrArg Prod.snd he)

theorem nearby_card (hU : 0 ≤ U) (hl : L < q) :
    (nearby U L q a σ).card = (family U L q (-σ*a)).card :=
  card_image_of_injOn (fraction_injective hU hl)

theorem nearby_sum (hU : 0 ≤ U) (hl : L < q) (f : ℤ × ℕ → ℝ) :
    ∑ x ∈ nearby U L q a σ, f x =
    ∑ p ∈ family U L q (-σ*a), f (fraction q a σ p) :=
  sum_image (fraction_injective hU hl)

end BeyondBox.SignedTest
