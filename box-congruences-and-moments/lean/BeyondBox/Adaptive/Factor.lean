module

public import BeyondBox.Adaptive.Fixed

/-!
# Only the outside factor determines membership in a class
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

open Divisor BeyondBox.Pairs.Fourier

variable {f : ℝ → ℂ}

namespace Slice

variable (l : Slice ε J)

def trace (w : ℕ) (f : ℝ → ℂ) (x : ℝ) := ∑ i ∈ l.choices w, f (x+log i)

theorem choices_mul (hw : 0 < w) (hc : l.clean w) :
    ((l.part w).divisors ×ˢ l.choices (w/l.part w)).image (fun x => x.1*x.2) = l.choices w := by
  let m := l.part w
  let r := w/l.part w
  have he : m*r = w := Nat.mul_div_cancel' (l.whole w)
  have ha : (m.divisors ×ˢ r.divisors).image (fun x => x.1*x.2) = w.divisors :=
    (factor_all (hc.coprime hw.ne')).trans (congrArg Nat.divisors he)
  have hh (d i) (hd : d ∈ m.divisors) (hi : i ∈ r.divisors) :
      l.belongs (d*i) (w/(d*i)) ↔ l.belongs i (r/i) := by
    have hm := (Nat.mem_divisors.mp hd).1
    have hr := (Nat.mem_divisors.mp hi).1
    have ht : w/(d*i) = (m/d)*(r/i) := by
      rw [Nat.div_eq_of_eq_mul_right (Nat.mul_pos (Nat.pos_of_mem_divisors hd)
        (Nat.pos_of_mem_divisors hi)) (show w=d*i*(m/d*(r/i)) by
        rw [mul_mul_mul_comm,Nat.mul_div_cancel' hm,Nat.mul_div_cancel' hr,he])]
    rw [ht]
    exact l.invariant hm (Nat.div_dvd_of_dvd hm)
  ext a
  constructor
  · intro h
    obtain ⟨⟨d,i⟩,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hd,hi⟩ := mem_product.mp hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha ▸ mem_image.mpr ⟨(d,i),mem_product.mpr ⟨hd,hi⟩,rfl⟩,
      (hh _ _ hd hi).mpr hb⟩
  intro h
  obtain ⟨h',hb⟩ := mem_filter.mp h
  rw [← ha] at h'
  obtain ⟨⟨d,i⟩,hi,rfl⟩ := mem_image.mp h'
  obtain ⟨hd,hi⟩ := mem_product.mp hi
  exact mem_image.mpr ⟨(d,i),mem_product.mpr ⟨hd,mem_filter.mpr ⟨hi,(hh _ _ hd hi).mp hb⟩⟩,rfl⟩

theorem trace_eq (hw : 0 < w) (hc : l.clean w) (f : ℝ → ℂ) (x : ℝ) :
    l.trace w f x = ∑ i ∈ l.choices (w/l.part w), value f (l.part w) (x+log i) := by
  have hi : Set.InjOn (fun x : Pair => x.1*x.2)
      ↑((l.part w).divisors ×ˢ l.choices (w/l.part w)) :=
    (factor_unique (hc.coprime hw.ne')).mono (by
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_product.mp hy
      exact mem_product.mpr ⟨h₁,(mem_filter.mp h₂).1⟩)
  rw [trace,← l.choices_mul hw hc,sum_image hi,sum_product,sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun d hd => ?_
  change f (x+log ((d*i:ℕ):ℝ)) = f (x+log i+log d)
  rw [Nat.cast_mul,log_mul (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')
    (by exact_mod_cast (Nat.pos_of_mem_divisors (mem_filter.mp hi).1).ne')]
  congr 1
  ring

theorem trace_le (hw : l.Good w) (hc : HasCompactSupport f) (hd : Continuous f) (b x : ℝ) :
    ‖l.trace w (translate f b) x‖ ≤ 2*exp (32*l.q) * score (translate f b) (l.part w) := by
  rw [l.trace_eq hw.pos hw.clean]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun (i : ℕ) _ => le_score b hc hd (l.part w) (x+log i))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((l.cost hw.pos.ne' hw.clean).trans
    (mul_le_mul_of_nonneg_left hw.assignments (by norm_num))) (score_nn b hc hd _)

end Slice

end Thin

end BeyondBox.Pairs
