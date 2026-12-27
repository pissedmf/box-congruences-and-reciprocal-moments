module

public import BeyondBox.AdjacentWeights.Arc

/-!
# Contrasts of adjacent denominator pairs on many frequencies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
open Real BeyondBox.Pairs.Targets

variable {q H K X : ℕ} [Fact q.Prime] {c : ZMod q} {P : ℝ} {u : ℕ}

def goodFreq (c : ZMod q) (u K X : ℕ) (P : ℝ) :=
  (near (phase c u) K X).filter fun k : ℕ =>
    ¬ close (phase c (u+1) * (k : ZMod q)) (16*P^22)

omit [Fact q.Prime] in
theorem close.mono {R T : ℝ} {x : ZMod q} (hx : close x R) (h : R ≤ T) : close x T := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨z,hz.trans h,e⟩

theorem close.neg {R : ℝ} {x : ZMod q} (hx : close x R) : close (-x) R := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨-z,by rwa [Int.cast_neg,abs_neg],by rw [Int.cast_neg,e]⟩

theorem split_close {R : ℝ} {x : ZMod q} (hx : close x R) (he : x ≠ 0) :
    ∃ z : ℕ, z ∈ Icc 1 ⌊R⌋₊ ∧ (x = z ∨ -x = z) := by
  obtain ⟨z,hz,e⟩ := hx
  have hne : z ≠ 0 := fun h => he (by rw [← e,h,Int.cast_zero])
  have ht : (z.natAbs : ℝ) ≤ R := by simpa using hz
  refine ⟨z.natAbs,mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne,Nat.le_floor ht⟩,?_⟩
  rw [← e]
  rcases le_total 0 z with h|h
  · left
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  right
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg]

private theorem covered (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hc : c ≠ 0) (hu : u ∈ Ico 1 H) :
    near (phase c u) K X ⊆ goodFreq c u K X P ∪
      ((joint c u X P).image Prod.fst ∪ (joint (-c) u X P).image Prod.fst) := by
  have hp := s.pos
  have hK := s.kp
  have hx : X < q := by
    have he : (X : ℝ) < q := by rw [s.eq]; exact hX.trans_lt (pow_lt_pow_right₀ s.big (by decide))
    exact_mod_cast he
  have ht : (q : ℝ) / (12*K) ≤ 16*P^22 := by
    rw [div_le_iff₀ (by positivity),s.eq]
    calc
      _ ≤ 16*P^22 * (6*P^9) := by linarith [show 0 < P^31 by positivity]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [s.kl]
  intro k hk
  rw [mem_union,mem_union]
  by_cases h : close (phase c (u+1) * (k : ZMod q)) (16*P^22)
  · obtain ⟨hki,hnear⟩ := mem_filter.mp hk
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hki
    have hne : phase c u * (k : ZMod q) ≠ 0 :=
      mul_ne_zero (div_ne_zero hc (cast_ne hu₁ (hu₂.trans s.hq))) (cast_ne hk₁ (hk₂.trans_lt hx))
    obtain ⟨z,hz,e|e⟩ := split_close (hnear.mono ht) hne
    · exact Or.inr (Or.inl (mem_image.mpr ⟨(k,z),mem_filter.mpr
        ⟨mem_hits.mpr ⟨mem_Icc.mp hki,mem_Icc.mp hz,e⟩,h⟩,rfl⟩))
    · have e₁ (v : ℕ) : phase (-c) v * (k : ZMod q) = -(phase c v * (k : ZMod q)) := by
        rw [phase,phase,neg_div,neg_mul]
      exact Or.inr (Or.inr (mem_image.mpr ⟨(k,z),mem_filter.mpr
        ⟨mem_hits.mpr ⟨mem_Icc.mp hki,mem_Icc.mp hz,(e₁ u).trans e⟩,
          by dsimp; rw [e₁]; exact h.neg⟩,rfl⟩))
  exact Or.inl (mem_filter.mpr ⟨hk,h⟩)

theorem frequent (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11) (hx : P^11 ≤ 12*(X : ℝ))
    (hc : c ≠ 0) (hu : u ∈ Ico 1 H)
    (h₁ : u ∉ rowBad c H X P) (h₂ : u ∉ rowBad (-c) H X P) :
    P^2 / 1000 ≤ ((goodFreq c u K X P).card : ℝ) := by
  have h := (card_le_card (covered s hX hc hu)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have hh : ((near (phase c u) K X).card : ℝ) ≤
      (goodFreq c u K X P).card + (((joint c u X P).card : ℝ) + (joint (-c) u X P).card) :=
    by exact_mod_cast h
  have e₁ : ((joint c u X P).card : ℝ) < P^2 / 10000 := lt_of_not_ge fun he =>
    h₁ (mem_filter.mpr ⟨hu,he⟩)
  have e₂ : ((joint (-c) u X P).card : ℝ) < P^2 / 10000 := lt_of_not_ge fun he =>
    h₂ (mem_filter.mpr ⟨hu,he⟩)
  linarith [many_near s hx (phase c u),sq_nonneg P]

end

section
open Real BeyondBox.Pairs.Targets

variable {q H K X : ℕ} [Fact q.Prime] {c : ZMod q} {P : ℝ} {u : ℕ}

def contrast (c : ZMod q) (K u k : ℕ) : ℝ :=
  (progression (phase c u * (k : ZMod q)) K).re -
  (progression (phase c (u+1) * (k : ZMod q)) K).re

theorem contrast_le (s : Scale q H K P) {k : ℕ} (hk : k ∈ goodFreq c u K X P) :
    P^9/8 ≤ contrast c K u k := by
  obtain ⟨h,hf⟩ := mem_filter.mp hk
  have hp := s.pos
  have hq := s.qp
  have hk := s.kp
  have hsmall : close (phase c u * (k : ZMod q)) ((q : ℝ)/(12*K)) := (mem_filter.mp h).2
  have h₁ := arc_lower (K := K) hsmall (by field_simp; norm_num)
  have h₂ := (Complex.re_le_norm _).trans (distant hf (by positivity) K)
  have h₃ : 2 * (q : ℝ) / (16*P^22) ≤ P^9/8 := by
    rw [s.eq]
    exact le_of_eq (by field_simp; ring)
  unfold contrast
  linarith [s.kl]

theorem contrast_energy (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hx : P^11 ≤ 12*(X : ℝ)) (hc : c ≠ 0) (hu : u ∈ Ico 1 H)
    (h₁ : u ∉ rowBad c H X P) (h₂ : u ∉ rowBad (-c) H X P) :
    P^20/64000 ≤ ∑ k ∈ Icc 1 X, contrast c K u k ^ 2 := by
  have hp := s.pos
  have hsub : goodFreq c u K X P ⊆ Icc 1 X := fun _ hk =>
    (mem_filter.mp (mem_filter.mp hk).1).1
  calc
    _ = P^2 / 1000 * (P^9/8)^2 := by ring
    _ ≤ ((goodFreq c u K X P).card : ℝ) * (P^9/8)^2 :=
      mul_le_mul_of_nonneg_right (frequent s hX hx hc hu h₁ h₂) (sq_nonneg _)
    _ = ∑ _k ∈ goodFreq c u K X P, (P^9/8)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ goodFreq c u K X P, contrast c K u k ^ 2 :=
      sum_le_sum fun _ hk => pow_le_pow_left₀ (by positivity) (contrast_le s hk) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

end

end BeyondBox.AdjacentWeights
