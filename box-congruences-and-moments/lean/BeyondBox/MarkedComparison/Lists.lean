module

public import BeyondBox.MarkedComparison.Bands
public import BeyondBox.MarkedComparison.Reserve

/-!
# Four residue lists per coordinate, with a separate reserve range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- Primary lists are ordered first. The ordering within each block
uses a fixed numbering of the tuple coordinates and the four residues. -/
abbrev Slot (κ : Type*) := Bool × κ × Fin 4

namespace Slot

variable {κ : Type*} [Fintype κ]

def code (s : Slot κ) :=
  (if s.1 then 4 * Fintype.card κ else 0) + 4 * (Fintype.equivFin κ s.2.1).val + s.2.2.val

theorem code_injective : Function.Injective (code (κ := κ)) := by
  rintro ⟨b,i,r⟩ ⟨b',i',r'⟩ h
  have h1 := (Fintype.equivFin κ i).isLt
  have h2 := (Fintype.equivFin κ i').isLt
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [code, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  subst b'
  simp only [code] at h
  have hi : i = i' := (Fintype.equivFin κ).injective (Fin.ext (by omega))
  have hr : r = r' := Fin.ext (by omega)
  rw [hi,hr]

def all (κ : Type*) [Fintype κ] : Finset ℕ := (univ : Finset (Slot κ)).image code

def block (κ : Type*) [Fintype κ] (b : Bool) : Finset ℕ :=
  (univ : Finset (κ × Fin 4)).image fun t => code (b,t)

theorem mem_block {l : ℕ} {b : Bool} :
    l ∈ block κ b ↔ ∃ i : κ, ∃ r : Fin 4, code (b,i,r) = l := by
  simp [block]

theorem all_eq : all κ = block κ false ∪ block κ true := by
  ext l
  rw [mem_union,mem_block,mem_block,all,mem_image]
  constructor
  · rintro ⟨⟨b,i,r⟩,_,rfl⟩
    cases b
    · exact Or.inl ⟨i,r,rfl⟩
    · exact Or.inr ⟨i,r,rfl⟩
  · rintro (⟨i,r,rfl⟩ | ⟨i,r,rfl⟩) <;> exact ⟨_,mem_univ _,rfl⟩

theorem block_lt : ∀ l ∈ block κ false, ∀ m ∈ block κ true, l < m := by
  intro l hl m hm
  obtain ⟨i,r,rfl⟩ := mem_block.mp hl
  obtain ⟨j,t,rfl⟩ := mem_block.mp hm
  have h := (Fintype.equivFin κ i).isLt
  simp only [code,Bool.false_eq_true,↓reduceIte]
  omega

theorem all_card : (all κ).card = 8 * Fintype.card κ := by
  rw [all,card_image_of_injective _ code_injective,card_univ]
  simp only [Slot,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

variable [Nonempty κ]

def decode : ℕ → Slot κ := Function.invFun code

theorem decode_code (s : Slot κ) : decode (code s) = s :=
  Function.leftInverse_invFun code_injective s

theorem code_decode {l : ℕ} (h : l ∈ all κ) : code (decode (κ := κ) l) = l := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  rw [decode_code]

end Slot

/-- The three cutoffs are the lower primary exponent, the interface with
the reserve range, and the upper reserve exponent, all on the log scale. -/
structure Layout (κ : Type*) where
  Y : ℕ
  cap : ℕ
  low : ℝ
  mid : κ → ℝ
  top : κ → ℝ

namespace Layout

variable {κ : Type*} (D : Layout κ)

def lower (s : Slot κ) := if s.1 then D.mid s.2.1 else D.low
def upper (s : Slot κ) := if s.1 then D.top s.2.1 else D.mid s.2.1

def indices (s : Slot κ) := (range D.cap).filter fun j =>
  j % 4 = s.2.2.val ∧ D.lower s ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ D.upper s

theorem exact_indices {s : Slot κ} (h : D.upper s ≤ (2:ℝ)^D.cap) (j : ℕ) :
    j ∈ D.indices s ↔ j % 4 = s.2.2.val ∧
      D.lower s ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ D.upper s := by
  rw [indices,mem_filter,mem_range]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  by_contra! hn
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_of_le hn)).not_ge
    (he.2.2.trans h)

theorem index_slot {s t : Slot κ} {j : ℕ} (he : s.2.1 = t.2.1)
    (hs : j ∈ D.indices s) (ht : j ∈ D.indices t) : s = t := by
  obtain ⟨_,hs',hl,hu⟩ := mem_filter.mp hs
  obtain ⟨_,ht',hl',hu'⟩ := mem_filter.mp ht
  have hr : s.2.2 = t.2.2 := Fin.ext (hs'.symm.trans ht')
  have hlt := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self j)
  have hb : s.1 = t.1 := by
    by_cases h : s.1 = true <;> by_cases g : t.1 = true
    · exact h.trans g.symm
    · simp only [lower,upper,h,g,he,↓reduceIte] at hl hu'
      exact (hlt.not_ge (hu'.trans hl)).elim
    · simp only [lower,upper,h,g,he,↓reduceIte] at hl' hu
      exact (hlt.not_ge (hu.trans hl')).elim
    · have h₁ : s.1 = false := by cases a : s.1 <;> first | rfl | exact (h a).elim
      have h₂ : t.1 = false := by cases a : t.1 <;> first | rfl | exact (g a).elim
      exact h₁.trans h₂.symm
  exact Prod.ext hb (Prod.ext he hr)

end Layout

end BeyondBox.MarkedComparison
