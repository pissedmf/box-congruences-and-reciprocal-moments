module

public import BeyondBox.TwistLogTest.Base
public import Mathlib.Data.Nat.Totient

/-!
# Exact split-root residues at an odd prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- Absolute value of the binary quartic on two natural representatives. -/
def absSplit (a b : ℕ) := a*b*((a-b)+(b-a))*(a+b)

private theorem prime_power_cases {p a b : ℕ} (e : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hba : b ≤ a) (hprim : ¬(p ∣ a ∧ p ∣ b))
    (hd : p^e ∣ a*b*(a-b)*(a+b)) :
    p^e ∣ a ∨ p^e ∣ b ∨ p^e ∣ a-b ∨ p^e ∣ a+b := by
  by_cases ha : p ∣ a
  · have hb : ¬p ∣ b := fun h => hprim ⟨ha,h⟩
    have hc := hp.coprime_iff_not_dvd.mpr hb
    have hm := hp.coprime_iff_not_dvd.mpr (mt (Nat.dvd_sub_iff_right hba ha).mp hb)
    have ht := hp.coprime_iff_not_dvd.mpr (mt (Nat.dvd_add_right ha).mp hb)
    exact Or.inl ((((hc.mul_right hm).mul_right ht).pow_left e).dvd_mul_right.mp
      (by simpa only [mul_assoc] using hd))
  by_cases hb : p ∣ b
  · have hc := hp.coprime_iff_not_dvd.mpr ha
    have hm := hp.coprime_iff_not_dvd.mpr (mt (Nat.dvd_sub_iff_left hba hb).mp ha)
    have ht := hp.coprime_iff_not_dvd.mpr (mt (Nat.dvd_add_left hb).mp ha)
    right
    left
    exact (((hc.mul_right hm).mul_right ht).pow_left e).dvd_mul_right.mp
      (by rw [mul_comm a b] at hd; simpa only [mul_assoc] using hd)
  have hc := (hp.coprime_iff_not_dvd.mpr ha).mul_right (hp.coprime_iff_not_dvd.mpr hb)
  have hx : p^e ∣ (a-b)*(a+b) :=
    (hc.pow_left e).dvd_mul_left.mp (by rwa [← mul_assoc])
  right
  right
  by_cases hm : p ∣ a-b
  · have ht : ¬p ∣ a+b := by
      intro ht
      have hh : p ∣ 2*a := by
        rw [show 2*a = a-b+(a+b) by omega]
        exact dvd_add hm ht
      exact hp2.not_ge (Nat.le_of_dvd (by decide) ((hp.dvd_mul.mp hh).resolve_right ha))
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr ht).pow_left e).dvd_mul_right.mp hx)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hm).pow_left e).dvd_mul_left.mp hx)

private lemma short_multiple {x q : ℕ} (hd : q ∣ x) (hx : x < q) : x = 0 := by
  by_contra hh
  exact hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hd)

private lemma ordered_residue {p a b e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hba : b ≤ a) (ha : a < p^e) (hprim : ¬(p ∣ a ∧ p ∣ b))
    (hd : p^e ∣ absSplit a b) : a = 0 ∨ b = 0 ∨ a = b ∨ a+b = p^e := by
  have hb := hba.trans_lt ha
  rw [absSplit,Nat.sub_eq_zero_of_le hba,add_zero] at hd
  rcases prime_power_cases e hp hp2 hba hprim hd with h | h | h | h
  · exact Or.inl (short_multiple h ha)
  · exact Or.inr (Or.inl (short_multiple h hb))
  · have := short_multiple h (by omega)
    omega
  · have := short_multiple (Nat.dvd_sub h (dvd_refl _)) (by omega)
    by_cases h0 : a+b = 0
    · omega
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h
    omega

theorem residue_iff {p a b e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : a < p^e) (hb : b < p^e) (hprim : ¬(p ∣ a ∧ p ∣ b)) :
    p^e ∣ absSplit a b ↔ a = 0 ∨ b = 0 ∨ a = b ∨ a+b = p^e := by
  constructor
  · intro hd
    rcases le_total b a with hl | hl
    · exact ordered_residue hp hp2 hl ha hprim hd
    · have hs : absSplit a b = absSplit b a := by unfold absSplit; ring
      have h' := ordered_residue hp hp2 hl hb (fun h => hprim h.symm) (hs ▸ hd)
      omega
  · rintro (rfl | rfl | rfl | hh)
    · simp [absSplit]
    · simp [absSplit]
    · simp [absSplit]
    · unfold absSplit
      rw [hh]
      exact dvd_mul_left _ _

def splitResidues (p e : ℕ) : Finset (ℕ × ℕ) :=
  (range (p^e) ×ˢ range (p^e)).filter fun z =>
    ¬(p ∣ z.1 ∧ p ∣ z.2) ∧ p^e ∣ absSplit z.1 z.2

def charts (q : ℕ) (z : Fin 4 × ℕ) : ℕ × ℕ :=
  if z.1 = 0 then (0,z.2) else if z.1 = 1 then (z.2,0)
  else if z.1 = 2 then (z.2,z.2) else (z.2,q-z.2)

def unitReps (q : ℕ) := (range q).filter q.Coprime

lemma unit_mem {p e t : ℕ} (hp : p.Prime) (he : 0 < e) :
    t ∈ unitReps (p^e) ↔ t < p^e ∧ ¬p ∣ t := by
  rw [unitReps,mem_filter,mem_range]
  exact and_congr_right fun _ =>
    ⟨fun h => hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (dvd_pow_self p he.ne') h),
      fun h => (hp.coprime_iff_not_dvd.mpr h).pow_left _⟩

theorem charts_inj {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 0 < e) :
    Set.InjOn (charts (p^e)) ↑((univ ×ˢ unitReps (p^e)) : Finset (Fin 4 × ℕ)) := by
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj hij
  obtain ⟨ha,ha'⟩ := (unit_mem hp he).mp (mem_product.mp hi).2
  obtain ⟨hb,hb'⟩ := (unit_mem hp he).mp (mem_product.mp hj).2
  have ha0 : a ≠ 0 := by intro hz; exact ha' (hz.symm ▸ dvd_zero _)
  have hb0 : b ≠ 0 := by intro hz; exact hb' (hz.symm ▸ dvd_zero _)
  obtain ⟨k,hk⟩ := (hp.odd_of_ne_two hp2.ne').pow (n := e)
  fin_cases i <;> fin_cases j <;> simp [charts] at hij ⊢ <;> omega

lemma residue_mem {p e a b : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (a,b) ∈ splitResidues p e ↔ a < p^e ∧ b < p^e ∧ ¬(p ∣ a ∧ p ∣ b) ∧
      (a=0 ∨ b=0 ∨ a=b ∨ a+b=p^e) := by
  simp only [splitResidues,mem_filter,mem_product,mem_range]
  exact ⟨fun ⟨⟨ha,hb⟩,h,hd⟩ => ⟨ha,hb,h,(residue_iff hp hp2 ha hb h).mp hd⟩,
    fun ⟨ha,hb,h,hd⟩ => ⟨⟨ha,hb⟩,h,(residue_iff hp hp2 ha hb h).mpr hd⟩⟩

theorem charts_eq {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 0 < e) :
    splitResidues p e = (univ ×ˢ unitReps (p^e)).image (charts (p^e)) := by
  apply Subset.antisymm
  · rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb,hprim,h⟩ := (residue_mem hp hp2).mp hz
    rcases h with h0 | h0 | h0 | h0
    · subst a
      have hn : ¬p ∣ b := fun h => hprim ⟨dvd_zero _,h⟩
      exact mem_image.mpr ⟨(0,b),mem_product.mpr
        ⟨mem_univ _,(unit_mem hp he).mpr ⟨hb,hn⟩⟩,rfl⟩
    · subst b
      have hn : ¬p ∣ a := fun h => hprim ⟨h,dvd_zero _⟩
      exact mem_image.mpr ⟨(1,a),mem_product.mpr
        ⟨mem_univ _,(unit_mem hp he).mpr ⟨ha,hn⟩⟩,rfl⟩
    · subst b
      have hn : ¬p ∣ a := fun h => hprim ⟨h,h⟩
      exact mem_image.mpr ⟨(2,a),mem_product.mpr
        ⟨mem_univ _,(unit_mem hp he).mpr ⟨ha,hn⟩⟩,rfl⟩
    · have hn : ¬p ∣ a := by
        intro hd
        have hd' : p ∣ a+b := by rw [h0]; exact dvd_pow_self _ he.ne'
        exact hprim ⟨hd,(Nat.dvd_add_right hd).mp hd'⟩
      refine mem_image.mpr ⟨(3,a),mem_product.mpr
        ⟨mem_univ _,(unit_mem hp he).mpr ⟨ha,hn⟩⟩,?_⟩
      change (a,p^e-a) = (a,b)
      rw [show p^e-a = b by omega]
  · intro z hz
    obtain ⟨⟨i,t⟩,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,ht'⟩ := (unit_mem hp he).mp (mem_product.mp hi).2
    have ht0 : t ≠ 0 := by intro h; exact ht' (h.symm ▸ dvd_zero _)
    fin_cases i
    · exact (residue_mem (a := 0) (b := t) hp hp2).mpr
        ⟨pow_pos hp.pos _,ht,fun h => ht' h.2,Or.inl rfl⟩
    · exact (residue_mem (a := t) (b := 0) hp hp2).mpr
        ⟨ht,pow_pos hp.pos _,fun h => ht' h.1,Or.inr (Or.inl rfl)⟩
    · exact (residue_mem (a := t) (b := t) hp hp2).mpr
        ⟨ht,ht,fun h => ht' h.1,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact (residue_mem (a := t) (b := p^e-t) hp hp2).mpr
        ⟨ht,by omega,fun h => ht' h.1,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem split_residue_count {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 0 < e) :
    (splitResidues p e).card = 4 * Nat.totient (p^e) := by
  rw [charts_eq hp hp2 he,card_image_of_injOn (charts_inj hp hp2 he),card_product,
    card_univ,Fintype.card_fin]
  rfl

end BeyondBox.TwistLogTest
