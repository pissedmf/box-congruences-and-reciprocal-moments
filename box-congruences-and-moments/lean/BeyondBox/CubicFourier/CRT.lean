module

public import BeyondBox.CubicFourier.Orthogonality

/-!
# The Chinese remainder factorization at an arbitrary signed frequency
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {p q r N : ℕ} [NeZero N]

/-- Every character of the cyclic group occurs as a frequency. A direct proof
using orthogonality also fixes the sign convention. -/
theorem index_char (ψ : AddChar (ZMod N) ℂ) :
    ∃ c : ZMod N, ∀ x, ψ x = ZMod.stdAddChar (x * c) := by
  let χ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)
  have htotal : (∑ c : ZMod N, ∑ x, ψ x * χ (c * x)) = (N : ℂ) := by
    unfold χ
    rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
    simp [ZMod.card]
  have h : ∃ c : ZMod N, ψ * χ.mulShift c = 1 := by
    by_contra! he
    have hz (c : ZMod N) : (∑ x, ψ x * χ (c * x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (he c)
    simp_rw [hz, sum_const_zero] at htotal
    exact (NeZero.ne (N : ℂ)) htotal.symm
  obtain ⟨c,hc⟩ := h
  refine ⟨-c, fun x => ?_⟩
  simp only [mul_eq_one_iff_eq_inv.mp hc, AddChar.inv_apply, AddChar.mulShift_apply, mul_neg,
    mul_comm c x, χ]

variable [Fact p.Prime]

theorem indexed_embedding (f : ZMod (p ^ 2) →+ ZMod N) (hi : Function.Injective f) :
    ∃ c : ZMod (p ^ 2), reduce p c ≠ 0 ∧ ∀ (x : ZMod (p ^ 2)) (h : ℤ),
      ZMod.stdAddChar (f x * (h : ZMod N)) = ZMod.stdAddChar (x * ((h : ZMod (p ^ 2)) * c)) := by
  obtain ⟨c,hc⟩ := index_char ((ZMod.stdAddChar : AddChar (ZMod N) ℂ).compAddMonoidHom f)
  change ∀ x, ZMod.stdAddChar (f x) = ZMod.stdAddChar (x * c) at hc
  refine ⟨c,?_,?_⟩
  · intro he
    have h0 : (p : ZMod (p ^ 2)) = 0 := by
      apply hi
      apply ZMod.injective_stdAddChar
      rw [hc, hc, (p_mul_zero_iff c).mpr he, zero_mul]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hp := (Fact.out : p.Prime).one_lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by rw [sq]; nlinarith) h0
  · intro x h
    rw [mul_comm (f x), ← zsmul_eq_mul, ← map_zsmul, hc, zsmul_eq_mul]
    congr 1
    ring

abbrev Slots (p q r : ℕ) := (ZMod (p ^ 2) × ZMod (q ^ 2)) × ZMod (r ^ 2)

variable [Fact q.Prime] [Fact r.Prime]

omit [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] in
def join (hpq : p.Coprime q) (hr : (p*q).Coprime r) :
    Slots p q r ≃+* ZMod ((p*q*r)^2) := by
  rw [mul_pow, mul_pow]
  exact ((RingEquiv.prodCongr (ZMod.chineseRemainder (hpq.pow 2 2)).symm
    (RingEquiv.refl _))).trans (ZMod.chineseRemainder (by
      rw [← mul_pow]; exact hr.pow 2 2)).symm

def allowed (E : Slots p q r ≃+* ZMod N) (m v : ZMod N)
    (s : Finset (Slots p q r)) :=
  univ.filter fun z => E.symm (v + m * z) ∈ s

omit [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] in
theorem allowed_sum (E : Slots p q r ≃+* ZMod N) (m v u : ZMod N)
    (hm : m * u = 1) (s : Finset (Slots p q r)) (h : ℤ) :
    (∑ z ∈ allowed E m v s, ZMod.stdAddChar (z * (h : ZMod N))) =
      ∑ t ∈ s, ZMod.stdAddChar (((E t - v) * u) * (h : ZMod N)) := by
  symm
  have back (t : Slots p q r) : E.symm (v + m * ((E t - v) * u)) = t := by
    rw [show v + m * ((E t - v) * u) = E t by
      rw [mul_left_comm m, hm, mul_one]; ring, RingEquiv.symm_apply_apply]
  refine sum_bij' (fun t _ => (E t - v) * u) (fun z _ => E.symm (v + m * z))
    (fun t ht => mem_filter.mpr ⟨mem_univ _, by rwa [back]⟩)
    (fun _ hz => (mem_filter.mp hz).2) (fun t _ => back t) ?_ (fun _ _ => rfl)
  intro z _
  rw [RingEquiv.apply_symm_apply, add_sub_cancel_left, mul_comm m, mul_assoc, hm, mul_one]

/-- Restricting the global additive character to the three CRT summands
gives fixed unit multipliers, simultaneous for every signed frequency. -/
theorem crt_phases (E : Slots p q r ≃+* ZMod N) (m u : ZMod N) (hm : m * u = 1) :
    ∃ a : ZMod (p ^ 2), ∃ b : ZMod (q ^ 2), ∃ c : ZMod (r ^ 2),
      reduce p a ≠ 0 ∧ reduce q b ≠ 0 ∧ reduce r c ≠ 0 ∧
      ∀ (x : ZMod (p ^ 2)) (y : ZMod (q ^ 2)) (z : ZMod (r ^ 2)) (v : ZMod N) (h : ℤ),
      ZMod.stdAddChar (((E ((x,y),z) - v) * u) * (h : ZMod N)) =
      ZMod.stdAddChar ((-v * u) * (h : ZMod N)) * ((ZMod.stdAddChar (x * ((h : ZMod (p ^ 2)) * a)) *
        ZMod.stdAddChar (y * ((h : ZMod (q ^ 2)) * b))) * ZMod.stdAddChar (z * ((h : ZMod (r ^ 2)) * c))) := by
  let f : Slots p q r →+ ZMod N :=
    { toFun := fun t => E t * u
      map_zero' := by simp
      map_add' := by intros; rw [map_add,add_mul] }
  have hf : Function.Injective f := by
    intro x y e
    have e' := congrArg (fun t : ZMod N => t * m) e
    change E x * u * m = E y * u * m at e'
    rw [mul_assoc, mul_assoc, mul_comm u m, hm, mul_one, mul_one] at e'
    exact E.injective e'
  let f₁ : ZMod (p ^ 2) →+ Slots p q r :=
    { toFun := fun x => ((x,0),0)
      map_zero' := rfl
      map_add' := by intros; ext <;> simp }
  let f₂ : ZMod (q ^ 2) →+ Slots p q r :=
    { toFun := fun y => ((0,y),0)
      map_zero' := rfl
      map_add' := by intros; ext <;> simp }
  let f₃ : ZMod (r ^ 2) →+ Slots p q r :=
    { toFun := fun z => ((0,0),z)
      map_zero' := rfl
      map_add' := by intros; ext <;> simp }
  obtain ⟨a,ha,ea⟩ := indexed_embedding (f.comp f₁)
    (hf.comp (show Function.Injective f₁ from fun _ _ e => congrArg (fun t => t.1.1) e))
  obtain ⟨b,hb,eb⟩ := indexed_embedding (f.comp f₂)
    (hf.comp (show Function.Injective f₂ from fun _ _ e => congrArg (fun t => t.1.2) e))
  obtain ⟨c,hc,ec⟩ := indexed_embedding (f.comp f₃)
    (hf.comp (show Function.Injective f₃ from fun _ _ e => congrArg Prod.snd e))
  refine ⟨a,b,c,ha,hb,hc, fun x y z v h => ?_⟩
  rw [← ea, ← eb, ← ec]
  simp only [← AddChar.map_add_eq_mul, AddMonoidHom.comp_apply]
  have he : ((x,y),z) = f₁ x + f₂ y + f₃ z := by ext <;> simp [f₁, f₂, f₃]
  rw [he, map_add, map_add]
  congr 1
  change ((E (f₁ x) + E (f₂ y) + E (f₃ z) - v) * u) * (h : ZMod N) =
    (-v * u) * (h : ZMod N) + (E (f₁ x) * u * (h : ZMod N) + E (f₂ y) * u * (h : ZMod N) + E (f₃ z) * u * (h : ZMod N))
  ring

private theorem mul_cartesian {X Y : Type*} (s : Finset X) (t : Finset Y)
    (f : X → ℂ) (g : Y → ℂ) :
    (∑ x ∈ s, f x) * (∑ y ∈ t, g y) = ∑ z ∈ s ×ˢ t, f z.1 * g z.2 := by
  rw [sum_product, sum_mul_sum]

theorem crt_sum (E : Slots p q r ≃+* ZMod N) (m u : ZMod N) (hm : m * u = 1) :
    ∃ a : ZMod (p ^ 2), ∃ b : ZMod (q ^ 2), ∃ c : ZMod (r ^ 2),
      reduce p a ≠ 0 ∧ reduce q b ≠ 0 ∧ reduce r c ≠ 0 ∧
      ∀ (s : Finset (ZMod (p ^ 2))) (t : Finset (ZMod (q ^ 2))) (w : Finset (ZMod (r ^ 2)))
        (v : ZMod N) (h : ℤ),
      (∑ z ∈ allowed E m v ((s ×ˢ t) ×ˢ w), ZMod.stdAddChar (z * (h : ZMod N))) =
        ZMod.stdAddChar ((-v * u) * (h : ZMod N)) * (((∑ x ∈ s, ZMod.stdAddChar (x * ((h : ZMod (p ^ 2)) * a))) *
          ∑ y ∈ t, ZMod.stdAddChar (y * ((h : ZMod (q ^ 2)) * b))) * ∑ z ∈ w, ZMod.stdAddChar (z * ((h : ZMod (r ^ 2)) * c))) := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := crt_phases E m u hm
  refine ⟨a,b,c,ha,hb,hc, fun s t w v h => ?_⟩
  rw [allowed_sum E m v u hm, mul_cartesian s t, mul_cartesian, mul_sum]
  exact sum_congr rfl fun z _ => e z.1.1 z.1.2 z.2 v h

end BeyondBox.CubicFourier
