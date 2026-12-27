module

public import BeyondBox.AdjacentWeights.Contrast
public import BeyondBox.AdjacentWeights.Signs

/-!
# Opposite signs on pairs and selection over all frequencies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
/-- Opposite choices in each pair. A final unpaired index gets zero. -/
def paired (H : ℕ) (b : ℕ → ℝ) (u : ℕ) :=
  if u ≤ 2 * (H / 2) then
    if u % 2 = 0 then - b (u/2) else b ((u+1)/2)
  else 0

def Adjacent (H : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ j ∈ Icc 1 (H/2), (w (2*j-1) = 1 ∨ w (2*j-1) = -1) ∧
    w (2*j) = - w (2*j-1)) ∧ (H % 2 = 1 → w H = 0)

variable {H j u v : ℕ} {b : ℕ → ℝ}

theorem odd_pair (b : ℕ → ℝ) (hj : j ∈ Icc 1 (H/2)) : paired H b (2*j-1) = b j := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rw [paired,ite_eq_left (by omega),ite_eq_right (by omega),show (2*j-1+1)/2 = j by omega]

theorem even_pair (b : ℕ → ℝ) (hj : j ∈ Icc 1 (H/2)) : paired H b (2*j) = -b j := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rw [paired,ite_eq_left (by omega),ite_eq_left (by omega),show 2*j/2 = j by omega]

theorem isAdjacent (H : ℕ) (hb : ∀ j, b j = 1 ∨ b j = -1) : Adjacent H (paired H b) := by
  constructor
  · intro j hj
    rw [odd_pair b hj,even_pair b hj]
    exact ⟨hb j,rfl⟩
  intro h
  rw [paired,ite_eq_right (by omega)]

theorem paired_abs (H u : ℕ) (hb : ∀ j, b j = 1 ∨ b j = -1) : |paired H b u| ≤ 1 := by
  have ht (j) : |b j| = 1 := by rcases hb j with h|h <;> simp [h]
  unfold paired
  split
  · split <;> simp [ht]
  simp

private theorem sum_even (b f : ℕ → ℝ) {N : ℕ} (hn : N ≤ H/2) :
    ∑ u ∈ Icc 1 (2*N), paired H b u * f u =
      ∑ j ∈ Icc 1 N, b j * (f (2*j-1) - f (2*j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hj : N+1 ∈ Icc 1 (H/2) := mem_Icc.mpr ⟨by omega,hn⟩
    rw [show 2*(N+1) = 2*N+1+1 by omega,
      sum_Icc_succ_top (by omega : 1 ≤ 2*N+1+1),sum_Icc_succ_top (by omega : 1 ≤ 2*N+1),
      sum_Icc_succ_top (by omega : 1 ≤ N+1),ih (by omega),
      show 2*N+1+1 = 2*(N+1) by omega,show 2*N+1 = 2*(N+1)-1 by omega,
      odd_pair b hj,even_pair b hj]
    ring

theorem pair_sum (H : ℕ) (b f : ℕ → ℝ) :
    ∑ u ∈ Icc 1 H, paired H b u * f u =
      ∑ j ∈ Icc 1 (H/2), b j * (f (2*j-1) - f (2*j)) := by
  rw [← sum_even b f (le_refl (H/2))]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro u hu hn
  rw [mem_Icc] at hu hn
  rw [paired,ite_eq_right (by omega),zero_mul]

theorem prefix_sum (hb : ∀ j, b j = 1 ∨ b j = -1) (h : v ≤ H) :
    |∑ u ∈ Icc 1 v, paired H b u| ≤ 1 := by
  have he := sum_even b (fun _ => 1) (Nat.div_le_div_right (c := 2) h)
  simp only [mul_one,sub_self,mul_zero,sum_const_zero] at he
  rcases show v = 2*(v/2) ∨ v = 2*(v/2)+1 by omega with hv|hv
  · nth_rw 1 [hv]
    rw [he,abs_zero]
    exact zero_le_one
  nth_rw 1 [hv]
  rw [sum_Icc_succ_top (by omega),he,zero_add]
  exact paired_abs _ _ hb

theorem interval (hb : ∀ j, b j = 1 ∨ b j = -1) (hu : 1 ≤ u) (hv : v ≤ H) :
    |∑ i ∈ Icc u v, paired H b i| ≤ 2 := by
  by_cases h : u ≤ v
  · have hs : Icc 1 v = Icc 1 (u-1) ∪ Icc u v := by
      ext i
      simp only [mem_Icc,mem_union]
      omega
    have hd : Disjoint (Icc 1 (u-1)) (Icc u v) := disjoint_left.mpr fun i hi hj => by
      rw [mem_Icc] at hi hj
      omega
    have ht := prefix_sum hb hv
    rw [hs,sum_union hd,abs_le] at ht
    have ht' := abs_le.mp (prefix_sum hb (show u-1 ≤ H by omega))
    rw [abs_le]
    constructor <;> linarith
  simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]

end

section
open Real

variable {q H K X : ℕ} [Fact q.Prime] {c : ZMod q} {P D : ℝ}

def goodPairs (c : ZMod q) (H X : ℕ) (P : ℝ) :=
  (Icc 1 (H/2)).filter fun j => 2*j-1 ∉ rowBad c H X P ∪ rowBad (-c) H X P

theorem good_card (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) :
    P^20 / 8 ≤ ((goodPairs c H X P).card : ℝ) := by
  let b := rowBad c H X P ∪ rowBad (-c) H X P
  let t := (Icc 1 (H/2)).filter fun j => 2*j-1 ∈ b
  have he : t.card ≤ b.card := by
    refine card_le_card_of_injOn (fun j => 2*j-1) (fun j hj => (mem_filter.mp hj).2) ?_
    intro i hi j hj e
    change 2*i-1 = 2*j-1 at e
    omega
  have hu : Icc 1 (H/2) ⊆ goodPairs c H X P ∪ t := by
    intro i hi
    by_cases h : 2*i-1 ∈ b
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  have hh := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (he.trans (card_union_le _ _)) _))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hv : (H : ℝ) ≤ 2 * (((goodPairs c H X P).card : ℝ) +
      ((rowBad c H X P).card + ((rowBad (-c) H X P).card : ℝ))) + 1 := by
    exact_mod_cast (show H ≤ 2 * ((goodPairs c H X P).card +
      ((rowBad c H X P).card + (rowBad (-c) H X P).card)) + 1 by omega)
  have hm := pow_le_pow_right₀ s.one (show 1 ≤ 20 by decide)
  rw [pow_one] at hm
  linarith [s.hl,s.large,few s hX hd hD hc,few s hX hd hD (neg_ne_zero.mpr hc)]

def diff (c : ZMod q) (K j : ℕ) := contrast c K (2*j-1)

theorem shared_signs (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hx : P^11 ≤ 12*(X : ℝ)) (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      P^30/16000 ≤ ∑ j ∈ Icc 1 (H/2), |form X (diff c K j) e| := by
  have hp := s.pos
  have hl (j : ℕ) (hj : j ∈ goodPairs c H X P) :
      P^10 / 2000 ≤ avg X (fun e => |form X (diff c K j) e|) := by
    obtain ⟨hi,he⟩ := mem_filter.mp hj
    rw [mem_Icc] at hi
    rw [mem_union,not_or] at he
    have hm : P^20 / 64000 ≤ mass X (diff c K j) :=
      contrast_energy s hX hx hc (mem_Ico.mpr (by omega)) he.1 he.2
    refine le_trans ?_ (first X (diff c K j))
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
    apply Real.le_sqrt_of_sq_le
    linarith [show 0 ≤ P^20 by positivity]
  let d := fun (j : ℕ) (e : ℕ → ℝ) => |form X (diff c K j) e|
  obtain ⟨e,he,h⟩ := avg_witness X (fun e => ∑ j ∈ goodPairs c H X P, d j e)
  rw [avg_sum] at h
  refine ⟨e,he,?_⟩
  calc
    _ = P^20 / 8 * (P^10 / 2000) := by ring
    _ ≤ ((goodPairs c H X P).card : ℝ) * (P^10 / 2000) :=
      mul_le_mul_of_nonneg_right (good_card s hX hd hD hc) (by positivity)
    _ = ∑ _j ∈ goodPairs c H X P, P^10 / 2000 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ goodPairs c H X P, avg X (d j) := sum_le_sum hl
    _ ≤ ∑ j ∈ goodPairs c H X P, d j e := h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end

end BeyondBox.AdjacentWeights
