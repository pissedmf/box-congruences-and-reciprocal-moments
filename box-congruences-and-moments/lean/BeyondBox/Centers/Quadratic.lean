module

public import BeyondBox.Centers.Triangle

/-!
# A quadratic progression on an arbitrary interval
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

open scoped ComplexConjugate

theorem conj_e (x : ℝ) : conj (e x) = e (-x) := by
  simp [e,Real.fourierChar_apply,← Complex.exp_conj,map_ofNat]

def quad (α : ℝ) (k n h : ℕ) := ∑ i ∈ Ioc k (k+n), e (h*α*(i:ℝ)^2)

theorem crossed (α : ℝ) (k n d m h : ℕ) :
    sumAt ((Ioc k (k+n)) ×ˢ (Ioc d (d+m))) (delta α) h =
      conj (quad α k n h) * quad α d m h := by
  rw [quad,quad,map_sum,sum_mul,sumAt,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [conj_e,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← e_add]
  unfold delta
  congr 1
  ring

theorem reflection (α : ℝ) (k n h : ℕ) :
    sumAt ((diagonalStrip k n).image Prod.swap) (delta α) h = conj (triangle α k n h) := by
  rw [triangle,sumAt,sumAt,sum_image (show Set.InjOn (@Prod.swap ℕ ℕ) ↑(diagonalStrip k n) by
    intro a _ b _ he
    simpa using congrArg Prod.swap he),map_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  rw [conj_e]
  unfold delta
  dsimp
  congr 1
  ring

theorem slope (α : ℝ) (k n h : ℕ) :
    sumAt ((Ioc k (k+n)).image fun i => (i,i)) (delta α) h = (n:ℂ) := by
  rw [sumAt,sum_image (by intro i _ j _ h; exact (Prod.mk.inj h).1)]
  simp [delta,e,Nat.card_Ioc]

theorem quad_square (α : ℝ) (k n h : ℕ) :
    ((‖quad α k n h‖:ℝ):ℂ)^2 =
      triangle α k n h + conj (triangle α k n h) + n := by
  let I := Ioc k (k+n)
  let U := diagonalStrip k n
  let V := U.image Prod.swap
  let D := I.image fun i => (i,i)
  have rV (z : ℕ × ℕ) : z ∈ V ↔ k < z.2 ∧ z.2 < z.1 ∧ z.1 ≤ k+n := by
    rw [show V = (diagonalStrip k n).image Prod.swap from rfl,mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact strip_iff.mp ha
    intro ha
    exact ⟨z.swap,strip_iff.mpr ha,rfl⟩
  have hu : I ×ˢ I = U ∪ V ∪ D := by
    ext ⟨i,j⟩
    simp only [mem_product,mem_union,rV,U,strip_iff,D,I,mem_image,Prod.mk.injEq,mem_Ioc]
    constructor
    · intro hh
      by_cases he : i = j
      · exact Or.inr ⟨i,hh.1,rfl,he⟩
      omega
    rintro (hx | ⟨l,hl,rfl,rfl⟩)
    · omega
    exact ⟨hl,hl⟩
  have h₁ : Disjoint U V := disjoint_left.mpr fun z hz hy =>
    (strip_iff.mp hz).2.1.not_ge (rV z |>.mp hy).2.1.le
  have h₂ : Disjoint (U ∪ V) D := by
    refine disjoint_left.mpr ?_
    rintro z hz hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hz with h|h
    · exact (lt_irrefl _) (strip_iff.mp h).2.1
    exact (lt_irrefl _) ((rV _).mp h).2.1
  rw [← Complex.conj_mul',← crossed,hu,← reflection,← slope α k n h]
  unfold sumAt
  rw [sum_union h₂,sum_union h₁]
  rfl

theorem quad_le (α : ℝ) (k n h : ℕ) : ‖quad α k n h‖^2 ≤ 2*major (2*α) n h := by
  have hh := norm_add_le (triangle α k n h + conj (triangle α k n h)) (n:ℂ)
  rw [← quad_square,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Complex.norm_natCast] at hh
  have hi := norm_add_le (triangle α k n h) (conj (triangle α k n h))
  rw [Complex.norm_conj] at hi
  unfold major
  linarith [triangle_le α k n h]

end Centers

end BeyondBox.Pairs
