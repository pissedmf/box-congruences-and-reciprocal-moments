module

public import BeyondBox.Statistics.Loss

/-!
# Regrouping by the product counts each positive ordered factorization
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

variable {X Y : ℕ} {s t : Finset ℕ} {p : ℕ × ℕ}

open Divisor BeyondBox.Pairs.Fourier

def scopedTo (f : ℕ → ℕ → ℂ) (X Y : ℕ) :=
  ∀ u v, 0 < u → 0 < v → f u v ≠ 0 → u ≤ X ∧ v ≤ Y

def evaluate (W : Finset ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ w ∈ W, ∑ u ∈ w.divisors, f u (w / u)

theorem regroup {f : ℕ → ℕ → ℂ} (W : Finset ℕ) (h : scopedTo f X Y) :
    evaluate W f = ∑ p ∈ box W X Y, f p.1 p.2 := by
  let s := W.sigma (fun w => w.divisors)
  let g (a : (_ : ℕ) × ℕ) := f a.2 (a.1 / a.2)
  have he : evaluate W f = ∑ a ∈ s, g a := (sum_sigma W (fun w => w.divisors) g).symm
  have ht (w u : ℕ) (hu : u ∈ w.divisors) : 0 < w/u :=
    Nat.div_pos (Nat.divisor_le hu) (Nat.pos_of_mem_divisors hu)
  have hs (a) (ha : a ∈ s) (hg : g a ≠ 0) : a.2 ≤ X ∧ a.1 / a.2 ≤ Y := by
    have hu := (mem_sigma.mp ha).2
    exact h _ _ (Nat.pos_of_mem_divisors hu) (ht _ _ hu) hg
  rw [he,← sum_filter_of_ne hs]
  refine sum_bij' (fun a _ => (a.2,a.1/a.2)) (fun p _ => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨w,u⟩ ha
    obtain ⟨ha,hu,hv⟩ := mem_filter.mp ha
    obtain ⟨hw,hd⟩ := mem_sigma.mp ha
    refine mem_box.mpr ⟨⟨Nat.pos_of_mem_divisors hd,hu⟩,⟨ht _ _ hd,hv⟩,?_⟩
    rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,hw⟩ := mem_box.mp hp
    have h₁ : 0 < u := hu.1
    have h₂ : 0 < v := hv.1
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hw,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(mul_pos h₁ h₂).ne'⟩⟩,hu.2,by simpa [Nat.mul_div_cancel_left _ h₁] using hv.2⟩
  · rintro ⟨w,u⟩ ha
    have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp
      (mem_sigma.mp (mem_filter.mp ha).1).2).1
    exact Sigma.ext hh (heq_of_eq rfl)
  · rintro ⟨u,v⟩ hp
    exact Prod.ext rfl (Nat.mul_div_cancel_left v (mem_box.mp hp).1.1)
  exact fun _ _ => rfl

theorem join (W : Finset ℕ) (G : ℕ → ℂ) (H : ℝ → ℂ) (x : ℝ) :
    evaluate W (fun u v => G (u*v) * H (x + log u)) =
      ∑ w ∈ W, G w * value H w x := by
  refine sum_congr rfl ?_
  intro w hw
  rw [value,mul_sum]
  exact sum_congr rfl fun u hu => by dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]

end Size

end BeyondBox.Pairs
