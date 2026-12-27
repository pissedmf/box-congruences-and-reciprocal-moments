module

public import BeyondBox.AdjacentWeights.Ray
public import BeyondBox.AdjacentWeights.Cross

/-!
# Exceptional simultaneous approximations at adjacent denominators
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
variable {q H K X : ℕ} {P D : ℝ}

/-- A signed integral representative of size at most R. -/
def close (x : ZMod q) (R : ℝ) : Prop := ∃ z : ℤ, |(z : ℝ)| ≤ R ∧ (z : ZMod q) = x

variable [Fact q.Prime] {c : ZMod q}

def phase (c : ZMod q) (u : ℕ) := c / u

theorem cast_ne {u : ℕ} (h : 0 < u) (hu : u < q) : (u : ZMod q) ≠ 0 := by
  intro he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hu,ZMod.val_zero] at hv
  exact h.ne' hv

theorem phase_mul {u : ℕ} (h : 0 < u) (hu : u < q) : (u : ZMod q) * phase c u = c :=
  mul_div_cancel₀ _ (cast_ne h hu)

def joint (c : ZMod q) (u X : ℕ) (P : ℝ) :=
  (hits (phase c u) X ⌊16*P^22⌋₊).filter fun p =>
    close (phase c (u+1) * (p.1 : ZMod q)) (16*P^22)

theorem joint_aligned (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    {u : ℕ} (hu : u ∈ Ico 1 H) (he : u ∉ exceptional c H P) :
    ∀ p ∈ joint c u X P, ∀ r ∈ joint c u X P, onRay p r := by
  intro p hp r hr
  have hp' := s.pos
  obtain ⟨hi,hj⟩ := mem_Ico.mp hu
  obtain ⟨hp,v,hv,ev⟩ := mem_filter.mp hp
  obtain ⟨hr,t,ht,et⟩ := mem_filter.mp hr
  obtain ⟨hk,hz,ez⟩ := mem_hits.mp hp
  obtain ⟨hl,hw,ew⟩ := mem_hits.mp hr
  by_contra h
  have hy : ((u : ZMod q)+1) * phase c (u+1) = c := by
    rw [← Nat.cast_add_one]
    exact phase_mul (by omega) ((Nat.succ_le_of_lt hj).trans_lt s.hq)
  have sm (i : ℕ) (hb : i ≤ X) : |((i : ℤ) : ℝ)| ≤ P^11 := by
    rw [Int.cast_natCast,Nat.abs_cast]
    exact (Nat.cast_le.mpr hb).trans hX
  have lg (i : ℕ) (hb : i ≤ ⌊16*P^22⌋₊) : |((i : ℤ) : ℝ)| ≤ 16*P^22 := by
    rw [Int.cast_natCast,Nat.abs_cast]
    exact (Nat.le_floor_iff (by positivity)).mp hb
  obtain ⟨a,b,d,ha,hb,hd,hd',e⟩ := cross_bound (k := p.1) (l := r.1) (z := p.2)
    (w := r.2) (v := v) (t := t) s.eq s.large
    (phase_mul hi (hj.trans s.hq)) hy
    (by simpa only [Int.cast_natCast] using ez.symm)
    (by simpa only [Int.cast_natCast] using ew.symm)
    (by simpa only [Int.cast_natCast] using ev)
    (by simpa only [Int.cast_natCast] using et)
    (sm _ hk.2) (sm _ hl.2) (lg _ hz.2) (lg _ hw.2) hv ht
    (by unfold onRay at h; exact_mod_cast h)
  exact he (mem_biUnion.mpr ⟨(a,b,d),mem_product.mpr
    ⟨mem_band ha,mem_product.mpr ⟨mem_band hb,mem_band hd⟩⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hj.le⟩,hd',e⟩⟩)

end

section
variable {q H K X : ℕ} {P D : ℝ} [Fact q.Prime] {c : ZMod q}

def crowded (c : ZMod q) (H X : ℕ) (P A : ℝ) :=
  (Ico 1 H).filter fun u => P^2 / A ≤ ((joint c u X P).card : ℝ)

private theorem line_bound {A : ℝ} (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hd : DivBound q D) (hD : D ≤ P) (c : ZMod q) (ha : 0 < A) (hm : 16*A ≤ P^22) :
    (((crowded c H X P A \ exceptional c H P).card : ℝ)) ≤ A * (1+16*A) * P^19 := by
  have hp := s.pos
  have hD₀ : 0 ≤ D := le_trans zero_le_one hd.one
  have hq : (H : ℝ) * ((16*A) * P^20) ≤ (q : ℝ)^2 := by
    rw [s.eq]
    calc
      _ ≤ P^20 * (P^22 * P^20) := by gcongr; exact s.hh
      _ = _ := by ring
  refine (short_denominators hd (T := A * P^9) (by positivity) (by positivity) hq
    _ c ?_).trans ?_
  · intro u hu
    obtain ⟨hf,he⟩ := mem_sdiff.mp hu
    obtain ⟨hi,hj⟩ := mem_filter.mp hf
    have hne : (joint c u X P).Nonempty := card_pos.mp (by
      have h : (0 : ℝ) < (joint c u X P).card := lt_of_lt_of_le (by positivity) hj
      exact_mod_cast h)
    obtain ⟨p,hp',hk,hz⟩ := first_hit (joint c u X P) (x := phase c u)
      (H := X) (K := ⌊16*P^22⌋₊) (filter_subset _ _) hne (joint_aligned s hX hi he)
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hi
    obtain ⟨hk₀,hz₀,ez⟩ := mem_hits.mp hp'
    refine ⟨mem_Icc.mpr ⟨hu₁,hu₂.le⟩,p.1,p.2,hk₀.1,?_,hz₀.1,?_,?_⟩
    · apply le_of_mul_le_mul_left _ (show 0 < P^2 / A by positivity)
      calc
        _ ≤ ((joint c u X P).card : ℝ)*p.1 := mul_le_mul_of_nonneg_right hj (by positivity)
        _ ≤ X := by exact_mod_cast hk
        _ ≤ P^11 := hX
        _ = _ := by field_simp
    · apply le_of_mul_le_mul_left _ (show 0 < P^2 / A by positivity)
      calc
        _ ≤ ((joint c u X P).card : ℝ)*p.2 := mul_le_mul_of_nonneg_right hj (by positivity)
        _ ≤ (⌊16*P^22⌋₊ : ℝ) := by exact_mod_cast hz
        _ ≤ 16*P^22 := Nat.floor_le (by positivity)
        _ = _ := by field_simp
    rw [← ez,← mul_assoc,phase_mul hu₁ (hu₂.trans s.hq)]
  rw [s.eq]
  have ht : 1 + (H : ℝ) * ((16*A) * P^20) / P^31 ≤ (1+16*A) * P^9 := by
    have hh : (H : ℝ) * ((16*A) * P^20) / P^31 ≤ (16*A) * P^9 := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right s.hh (by positivity)).trans (le_of_eq (by ring))
    linarith [one_le_pow₀ s.one (n := 9)]
  calc
    _ ≤ A * P^9 * ((1+16*A) * P^9 * P) := by gcongr
    _ = _ := by ring

theorem crowded_bound {A : ℝ} (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) (ha : 0 < A) (hm : 16*A ≤ P^22) :
    ((crowded c H X P A).card : ℝ) ≤ (A*(1+16*A) + 10000000)*P^19 := by
  have hp := s.pos
  have hc' := exceptional_card hc s.hq s.one
  have hl := line_bound s hX hd hD c ha hm
  have h : (crowded c H X P A).card ≤
      (crowded c H X P A \ exceptional c H P).card + (exceptional c H P).card := by
    have hs : crowded c H X P A ⊆ (crowded c H X P A \ exceptional c H P) ∪ exceptional c H P := by
      intro v hv
      by_cases he : v ∈ exceptional c H P
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,he⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have h' : ((crowded c H X P A).card : ℝ) ≤
      ((crowded c H X P A \ exceptional c H P).card : ℝ) + (exceptional c H P).card :=
    by exact_mod_cast h
  linarith [pow_le_pow_right₀ s.one (show 17 ≤ 19 by decide)]

def rowBad (c : ZMod q) (H X : ℕ) (P : ℝ) := crowded c H X P 10000

theorem few (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) :
    ((rowBad c H X P).card : ℝ) ≤ (H : ℝ)/32 := by
  have hp := s.pos
  have hm := pow_le_pow_right₀ s.one (show 1 ≤ 22 by decide)
  rw [pow_one] at hm
  refine (crowded_bound s hX hd hD hc (by norm_num : (0 : ℝ) < 10000)
    (by linarith [s.large])).trans ?_
  have ht := mul_le_mul_of_nonneg_right s.large (show 0 ≤ P^19 by positivity)
  linarith [s.hl,show 0 ≤ P^19 by positivity]

end

end BeyondBox.AdjacentWeights
