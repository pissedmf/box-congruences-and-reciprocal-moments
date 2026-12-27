module

public import BeyondBox.SparseSieve.LargeSquare
public import BeyondBox.SignedTest.Planar
public import Mathlib.Data.ZMod.Basic

/-!
# Finite quotient and shortest vectors for the two-coefficient lattice
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open SignedTest

def linearMap (q₀ q₁ d : ℕ) : (ℤ × ℤ) →+ ZMod d where
  toFun v := (signedForm q₀ q₁ v : ZMod d)
  map_zero' := by simp [signedForm]
  map_add' u v := by simp [signedForm,add_mul]; ring

variable {q₀ q₁ d : ℕ} {T : ℝ}

theorem linearMap_zero {v : ℤ × ℤ} :
    linearMap q₀ q₁ d v = 0 ↔ (d:ℤ) ∣ signedForm q₀ q₁ v :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem linearMap_surjective [NeZero d] (hq : q₀.Coprime q₁) :
    Function.Surjective (linearMap q₀ q₁ d) := by
  obtain ⟨a,b,h⟩ := hq.isCoprime
  intro z
  refine ⟨((z.val:ℤ)*a,(z.val:ℤ)*b), ?_⟩
  have he : signedForm q₀ q₁ ((z.val:ℤ)*a,(z.val:ℤ)*b) = z.val := by
    unfold signedForm
    dsimp only
    linear_combination (z.val:ℤ)*h
  change (signedForm q₀ q₁ ((z.val:ℤ)*a,(z.val:ℤ)*b) : ZMod d) = z
  rw [he,Int.cast_natCast,ZMod.natCast_zmod_val]

def asInt (x : Point) : ℤ × ℤ := (x.1,x.2)

theorem asInt_mem (hT : 0 ≤ T) (x : Point) :
    asInt x ∈ rect T T T T ↔ x ∈ grid T := by
  rw [mem_rect,mem_grid hT]
  simp [asInt,two_mul]

theorem asInt_zero (x : Point) :
    linearMap q₀ q₁ d (asInt x) = 0 ↔ d ∣ form q₀ q₁ x := by
  rw [linearMap_zero,signedForm,asInt,form]
  dsimp only
  exact_mod_cast Iff.rfl

theorem grid_card (hT : 0 ≤ T) (q₀ q₁ d : ℕ) :
    ((grid T).filter fun x => d ∣ form q₀ q₁ x).card =
      ((rect T T T T).filter fun x => linearMap q₀ q₁ d x = 0).card := by
  refine card_bij (fun x _ => asInt x) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter,asInt_mem hT,asInt_zero]
    exact mem_filter.mp hx
  · intro x _ y _ h
    simp only [asInt,Prod.mk.injEq,Int.natCast_inj] at h
    exact Prod.ext h.1 h.2
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    have h := mem_rect.mp h₁
    have hx : 0 ≤ v.1 := by exact_mod_cast hT.trans h.1.1.le
    have hy : 0 ≤ v.2 := by exact_mod_cast hT.trans h.2.1.le
    let x : Point := (v.1.toNat,v.2.toNat)
    have he : asInt x = v := Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)
    refine ⟨x,?_,he⟩
    rw [mem_filter,← asInt_mem hT,← asInt_zero,he]
    exact ⟨h₁,h₂⟩

def short (q₀ q₁ d : ℕ) (t : ℝ) : Prop :=
  ∃ v : ℤ × ℤ, (d:ℤ) ∣ signedForm q₀ q₁ v ∧ v ≠ 0 ∧
    |(v.1:ℝ)| ≤ t ∧ |(v.2:ℝ)| ≤ t

private theorem filter_choice {ι : Type} {s : Finset ι} {p : ι → Prop}
    {d₁ d₂ : DecidablePred p} {a b : ℝ}
    (h : |((@Finset.filter ι p d₁ s).card:ℝ) - a| ≤ b) :
    |((@Finset.filter ι p d₂ s).card:ℝ) - a| ≤ b := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

theorem divisor_discrepancy (hT : 0 < T) (hq : q₀.Coprime q₁) (hd : 0 < d) :
    ∃ t : ℝ, 1 ≤ t ∧ short q₀ q₁ d t ∧
      remainder (grid T) (form q₀ q₁) (T*T) d ≤ 1000 * (1 + T * (1/t)) := by
  let : NeZero d := ⟨hd.ne'⟩
  have he : ∃ v, linearMap q₀ q₁ d v = 0 ∧ v ≠ 0 := by
    refine ⟨((d:ℤ),0),linearMap_zero.mpr ?_,?_⟩
    · simp [signedForm]
    · simp [hd.ne']
  obtain ⟨t,ht,hmin,v,hv,hv',h₁,h₂⟩ :=
    shortest (linearMap q₀ q₁ d) one_pos one_pos he
  simp only [mul_one] at h₁ h₂ hmin
  refine ⟨t, ?_, ⟨v,linearMap_zero.mp hv,hv',h₁,h₂⟩, ?_⟩
  · by_contra! hlt
    have hz (w : ℤ) (hw : |(w:ℝ)| ≤ t) : w = 0 := by
      have h : |w| < 1 := by exact_mod_cast hw.trans_lt hlt
      rw [abs_lt] at h
      omega
    exact hv' (Prod.ext (hz _ h₁) (hz _ h₂))
  · have h := planar (linearMap q₀ q₁ d) (linearMap_surjective hq) T T hT hT
      (div_pos ht hT) (by simpa only [div_mul_cancel₀ _ hT.ne'] using hmin)
    rw [remainder,grid_card hT.le]
    rw [ZMod.card,show 1 / (t/T) = T * (1/t) by field_simp] at h
    exact filter_choice h

end BeyondBox.SparseSieve
