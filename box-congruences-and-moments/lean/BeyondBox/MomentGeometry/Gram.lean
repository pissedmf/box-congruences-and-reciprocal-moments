module

public import BeyondBox.MomentGeometry.Average
public import Mathlib.Tactic.Positivity

/-!
# The Frobenius estimate implies an injective evaluation map
-/

@[expose] public section

noncomputable section

section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {π : ℝ}

def gram (b : X → I → ℝ) (i j : I) := ∑ x, b x i * b x j

def error (b : X → I → ℝ) (π : ℝ) (ij : I × I) :=
  gram b ij.1 ij.2 - (if ij.1 = ij.2 then π else 0)

def Detects (b : X → I → ℝ) : Prop :=
  ∀ w : I → ℝ, (∀ x, ∑ i, w i * b x i = 0) → ∀ i, w i = 0

omit [DecidableEq I] in
theorem quadratic (b : X → I → ℝ) (w : I → ℝ) :
    (∑ ij : I × I, gram b ij.1 ij.2 * (w ij.1 * w ij.2)) =
      ∑ x, (∑ i, w i * b x i)^2 := by
  unfold gram
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,sq,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem detects (b : X → I → ℝ) (h : (∑ ij, error b π ij ^ 2) < π^2) :
    Detects b := by
  intro w hw i
  by_contra hi
  let a := ∑ j, w j ^ 2
  have ha : 0 < a := (sq_pos_of_ne_zero hi).trans_le
    (single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i))
  have hq : (∑ ij : I × I, (if ij.1 = ij.2 then π else 0) * (w ij.1*w ij.2)) =
      π * a := by
    simp [Fintype.sum_prod_type,ite_mul,a,mul_sum,sq]
  have he : (∑ ij, error b π ij * (w ij.1*w ij.2)) = -(π*a) := by
    simp only [error,sub_mul,sum_sub_distrib,quadratic,hw,hq,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero,zero_sub]
  have hs : (∑ ij : I × I, (w ij.1 * w ij.2)^2) = a ^ 2 := by
    rw [Fintype.sum_prod_type,sq a]
    simp only [mul_pow,← mul_sum,← sum_mul,a]
  have hc := sum_mul_sq_le_sq_mul_sq univ (error b π) (fun ij => w ij.1 * w ij.2)
  rw [he,neg_sq,mul_pow,hs] at hc
  exact (mul_lt_mul_of_pos_right h (sq_pos_of_pos ha)).not_ge hc

/-- A mean square bound on each entry controls the entire Gram matrix. -/
theorem frobenius {Ω : Type} [Fintype Ω] [Nonempty Ω] (b : Ω → X → I → ℝ)
    {u : ℝ} (h : ∀ ij, avg (fun ω => error (b ω) π ij ^ 2) ≤ u)
    (hsmall : (Fintype.card I:ℝ)^2 * u < π^2) :
    ∃ ω, Detects (b ω) := by
  have hh : avg (fun ω => ∑ ij, error (b ω) π ij ^ 2) < π^2 := by
    rw [avg_sum]
    refine (sum_le_sum fun ij _ => h ij).trans_lt ?_
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,sq] using hsmall
  obtain ⟨ω,hω⟩ := obtain_lt hh
  exact ⟨ω,detects _ hω⟩

end BeyondBox.MomentGeometry.Selection

end

/-!
## Sampling an arbitrary fixed number of polynomial coordinates
-/

section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ I J X : Type} [Fintype κ] [Fintype X] [DecidableEq I] [DecidableEq J]
  {ℓ : ℕ} [Fact ℓ.Prime] {π η M : ℝ}

structure Frame (b : X → I → ℝ) (η : ℝ) : Prop where
  orth : ∀ i j, gram b i j = if i = j then 1 else 0
  small : ∀ x i, (b x i)^2 ≤ η

structure Features (c : ZMod ℓ → J → ℝ) (π M : ℝ) : Prop where
  orth : ∀ i j, avg (fun u => c u i * c u j) = if i = j then π else 0
  small : ∀ u j, (c u j)^2 ≤ M

variable {b : X → I → ℝ} {c : ZMod ℓ → J → ℝ}

theorem Frame.fourth (H : Frame b η) (i j : I) :
    (∑ x, (b x i * b x j)^2) ≤ η := by
  have he : (∑ x, (b x j)^2) = 1 := by simpa [gram,sq] using H.orth j j
  simp only [mul_pow]
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (H.small x i)
    (sq_nonneg (b x j))).trans_eq (by rw [← mul_sum,he,mul_one])

theorem Features.fourth (H : Features c π M) (i j : J) :
    avg (fun u => (c u i * c u j)^2) ≤ M*π := by
  have he : avg (fun u => (c u j)^2) = π := by simpa [sq] using H.orth j j
  simp only [mul_pow]
  exact (avg_le fun u => mul_le_mul_of_nonneg_right (H.small u i)
    (sq_nonneg (c u j))).trans_eq (by rw [avg_left,he])

def sample (s : X → κ → ZMod ℓ) (b : X → I → ℝ) (c : ZMod ℓ → J → ℝ)
    (a : Form κ ℓ) (x : X) (q : I × J) := b x q.1 * c (affine (s x) a) q.2

theorem entry (s : X → κ → ZMod ℓ) (hs : Function.Injective s)
    (H : Frame b η) (G : Features c π M) (hp : 0 ≤ π) (hM : 0 ≤ M)
    (ij : (I × J) × (I × J)) :
    avg (fun a => error (sample s b c a) π ij ^ 2) ≤ η * (M*π) := by
  rcases ij with ⟨⟨i,j⟩,⟨k,l⟩⟩
  let f := fun x => b x i * b x k
  let g := fun u => c u j * c u l
  have he (a) : error (sample s b c a) π ((i,j),(k,l)) =
      ∑ x, f x * (g (affine (s x) a) - avg g) := by
    simp only [error,mul_sub,sum_sub_distrib,← sum_mul]
    have hm : (∑ x, f x) * avg g = if (i,j) = (k,l) then π else 0 := by
      change gram b i k * _ = _
      unfold g
      rw [H.orth,G.orth]
      by_cases h : i = k <;> by_cases h' : j = l <;> simp [h,h']
    rw [hm]
    congr 1
    exact sum_congr rfl fun x _ => by simp only [f,g,sample]; ring
  simp_rw [he]
  exact (weighted s hs f g).trans ((mul_le_mul_of_nonneg_left (G.fourth j l)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (H.fourth i k) (mul_nonneg hM hp)))

/-- A single residue form tests the whole tensor of restricted site
polynomials and univariate coefficients. The feature columns vanish
outside the retained interval. -/
theorem select [Fintype I] [Fintype J] (s : X → κ → ZMod ℓ) (hs : Function.Injective s)
    (H : Frame b η) (G : Features c π M) (hp : 0 < π) (hM : 0 ≤ M)
    (hm : (Fintype.card (I × J) : ℝ)^2 * (η*M) < π) :
    ∃ a, Detects (sample s b c a) := by
  refine frobenius (sample s b c) (entry s hs H G hp.le hM) ?_
  simpa only [← mul_assoc,sq] using mul_lt_mul_of_pos_right hm hp

end BeyondBox.MomentGeometry.Selection

end
