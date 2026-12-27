module

public import BeyondBox.Hooley.Weights
public import BeyondBox.Targets.Lifts

/-!
# Counting product representations and lifting residue blocks
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-! ## Restricted divisors in the product box -/

section

variable {m w : ℕ}

def box (m : ℕ) := segmentN m ×ˢ segmentN m

def fibre (m w : ℕ) := (box m).filter (fun x => x.1*x.2 = w)

theorem mem_box {i j : ℕ} : (i,j) ∈ box m ↔ (0 < i ∧ i ≤ m) ∧ 0 < j ∧ j ≤ m := by
  rw [box,mem_product,segmentN,mem_Icc,mem_Icc]
  rfl

theorem product_range (m : ℕ) :
    ∀ x ∈ box m, x.1*x.2 ∈ segmentN (m^2) := by
  rintro ⟨i,j⟩ hx
  obtain ⟨⟨hi,h₁⟩,hj,h₂⟩ := mem_box.mp hx
  rw [sq]
  exact mem_Icc.mpr ⟨Nat.mul_pos hi hj,Nat.mul_le_mul h₁ h₂⟩

private theorem fibre_cover (m w : ℕ) :
    (fibre m w).image Prod.fst ⊆
      (range (⌊log ((m^2:ℕ):ℝ) - log w⌋₊ + 1)).biUnion
        (fun j : ℕ => window w (log m - j - 1)) := by
  intro i hi
  obtain ⟨⟨i,k⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨h,hw⟩ := mem_filter.mp h
  obtain ⟨⟨hi,hm⟩,hk,hn⟩ := mem_box.mp h
  change i*k = w at hw
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl := log_le_log hi' (Nat.cast_le.mpr hm)
  have hu := log_le_log hk' (Nat.cast_le.mpr hn)
  let j := ⌊log m - log i⌋₊
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_iff.mpr ?_),?_⟩
  · apply Nat.floor_mono
    rw [← hw,Nat.cast_pow,log_pow,Nat.cast_mul,log_mul hi'.ne' hk'.ne']
    push_cast
    linarith
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ?_,?_⟩
  · rw [← hw]
    exact ⟨dvd_mul_right _ _,Nat.ne_of_gt (Nat.mul_pos hi hk)⟩
  change log i ∈ Set.Ioc _ _
  have h₁ : (j:ℝ) ≤ log m - log i := Nat.floor_le (sub_nonneg.mpr hl)
  have h₂ : log m - log i < (j:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨by linarith,by linarith⟩

theorem fibre_le (hw : w ∈ segmentN (m^2)) :
    ((fibre m w).card:ℝ) ≤ weight (m^2) w * delta w := by
  have hinj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (↑(fibre m w)) := by
    rintro ⟨i,k⟩ h ⟨i',k'⟩ h' (he : i = i')
    subst i'
    obtain ⟨hi,hw⟩ := mem_filter.mp h
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_box.mp hi).1.1
      (hw.trans (mem_filter.mp h').2.symm))
  let J := ⌊log ((m^2:ℕ):ℝ) - log w⌋₊
  rw [← card_image_of_injOn hinj]
  refine (Nat.cast_le.mpr ((card_le_card (fibre_cover m w)).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ range (J+1), delta w := sum_le_sum fun _ _ => window_le _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      refine mul_le_mul_of_nonneg_right ?_ (delta_nonneg _)
      obtain ⟨hp,hb⟩ := mem_Icc.mp hw
      have hp' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w from hp)
      have h : (J:ℝ) ≤ log ((m^2:ℕ):ℝ) - log w :=
        Nat.floor_le (sub_nonneg.mpr (log_le_log hp' (Nat.cast_le.mpr hb)))
      linarith [weight_log hw]

def chosen (P : ℕ → Prop) (m : ℕ) := (box m).filter fun x => P (x.1*x.2)

theorem products_le (r : ℚ) (u l : ℝ) (m : ℕ) :
    ((chosen (Arc.inside r u l) m).card:ℝ) ≤
      ∑ w ∈ segmentN (m^2), selected r u l (m^2) w * delta w := by
  rw [chosen,← sum_boole,← sum_fiberwise_of_maps_to' (product_range m)
    (fun w => if Arc.inside r u l w then (1:ℝ) else 0)]
  refine sum_le_sum fun w hw => ?_
  rw [sum_const,nsmul_eq_mul,selected]
  split
  · rw [mul_one]
    exact fibre_le hw
  · rw [mul_zero,zero_mul]

end

/-! ## Blocks of consecutive targets with their full multiplicities -/

section

open Arc

open Targets

variable {r : ℚ} {z : ℤ} {m k : ℕ}

theorem short_block (r : ℚ) (z : ℤ) (m : ℕ) (hk : k ≤ r.den) :
    Targets.block r.num z r.den m m k =
      ((chosen (inside r (startAt r z) ((k:ℝ)/r.den)) m).card:ℝ) := by
  let l := (k:ℝ)/r.den
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hl : 0 ≤ l := by unfold l; positivity
  have hu : l ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hk)
  rw [chosen,box,← sum_boole,sum_product,Targets.block]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he := pieces hl hu r (startAt r z) (i*j) 1
  rw [sum_range_one,Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul] at he
  unfold l at he
  rw [lifts] at he
  simpa only [Nat.cast_mul,mul_assoc] using he.symm

theorem long_block (r : ℚ) (z : ℤ) (m : ℕ) (hk : r.den ≤ k) :
    Targets.block r.num z r.den m m k ≤ (m:ℝ)^2 * (2*((k:ℝ)/r.den)) := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hl : 1 ≤ (k:ℝ)/r.den := (one_le_div hp).mpr (Nat.cast_le.mpr hk)
  have he (i j : ℕ) :
      (((segmentN k).filter fun t : ℕ => r.num*i*j ≡ z+t [ZMOD (r.den:ℤ)]).card:ℝ)
        ≤ 2*((k:ℝ)/r.den) := by
    have h := upper_count (show startAt r z-(r:ℝ)*(i*j:ℕ) ≤
      startAt r z+(k:ℝ)/r.den-(r:ℝ)*(i*j:ℕ) by linarith)
    rw [lifts] at h
    simp only [Nat.cast_mul,mul_assoc] at h ⊢
    linarith
  unfold Targets.block
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans_eq ?_
  rw [sum_const,sum_const,segment_card,nsmul_eq_mul,nsmul_eq_mul]
  ring

/-- Passing from reduced fractions back to arbitrary coprime numerator/denominator data. -/
theorem as_rat {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) :
    ∃ r : ℚ, r.num = a ∧ r.den = q :=
  ⟨⟨a,q,hq.ne',by simpa using Int.isCoprime_iff_nat_coprime.mp ha⟩,rfl,rfl⟩

end

end BeyondBox.Hooley
