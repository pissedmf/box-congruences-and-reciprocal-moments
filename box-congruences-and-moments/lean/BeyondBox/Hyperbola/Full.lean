module

public import BeyondBox.Hyperbola.Class

/-!
# Exactly d representatives of a class of period q/d
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

def track (q m : ℕ) (w : ℤ) :=
  (segmentN q).filter (fun v : ℕ => (m:ℤ) ∣ w-v)

theorem exact_period (hm : 0 < m) (w : ℤ) (d : ℕ) :
    (track (m*d) m w).card = d := by
  let x : ℝ := (w:ℝ)/m-d
  have he : (integers x (x+d)).card = d := by
    rw [integers,Int.card_Ico,Int.ceil_add_natCast,add_sub_cancel_left,Int.toNat_natCast]
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hs (z : ℤ) : z ∈ integers x (x+d) ↔ 0 < w-m*z ∧ w-m*z ≤ m*d := by
    rw [mem_integers,Set.mem_Ico]
    unfold x
    rw [sub_add_cancel,lt_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
    have hf : (0 < w-m*z ∧ w-m*z ≤ m*d) ↔
        ((0:ℝ)<(w:ℝ)-m*z ∧ (w:ℝ)-m*z ≤ m*d) := by norm_cast
    rw [hf]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine Eq.trans ?_ he
  symm
  apply card_bij (fun z _ => (w-m*z).toNat)
  · intro z hz
    obtain ⟨hl,hu⟩ := (hs z).mp hz
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),z,?_⟩
    omega
  · intro z hz t ht h
    have hl := (hs z).mp hz
    have hr := (hs t).mp ht
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
    omega
  intro v hv
  obtain ⟨hv,z,hz⟩ := mem_filter.mp hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hv
  have hg : (v:ℤ) ≤ (m:ℤ)*d := by exact_mod_cast hu
  refine ⟨z,(hs z).mpr ?_,?_⟩ <;> omega

theorem complete_row (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) (h : ℤ) (u : ℕ) :
    ((segmentN q).filter (fun v => congr a h q (u,v))).card =
      if (q.gcd u:ℤ) ∣ h then q.gcd u else 0 := by
  split
  · rename_i hh
    obtain ⟨w,hw⟩ := witness ha hh
    have he := exact_period (quotient_pos hq (Nat.gcd_dvd_left q u)) w (q.gcd u)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q u)] at he
    rw [← he]
    congr 1
    ext v
    simp only [track,mem_filter,period hq ha hw]
  rename_i hh
  rw [card_eq_zero,filter_eq_empty_iff]
  exact fun _ _ hv => hh (required hv)

end Hyperbola

end BeyondBox.Pairs
