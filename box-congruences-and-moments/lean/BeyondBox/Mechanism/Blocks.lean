module

public import BeyondBox.Mechanism.Decay

/-!
# Four disjoint blocks of multiples of a common root
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def four (p m : ℕ) (a : (ℕ × ℕ) × (ℕ × ℕ)) : Four :=
  ⟨(a.1.1*p,(m+a.1.2)*p),((2*m+a.2.1)*p,(3*m+a.2.2)*p)⟩

theorem four_injective (hp : 0 < g) (m : ℕ) : Function.Injective (four g m) := by
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨e,f⟩,h,i⟩ he
  simp only [four,Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,mul_left_inj' hp.ne',
    add_right_inj] at he ⊢
  exact he

theorem squares_same (p i j : ℕ) : same (p^2) (i*p) (j*p) := by
  have h (a : ℕ) : (a*p)^2 ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (dvd_mul_left ..) 2)
  exact (h i).trans (h j).symm

theorem four_mem (hp : 0 < g) (hm : 4*m ≤ n) :
    Set.MapsTo (four g m) (boxGrid m ×ˢ boxGrid m : Finset _) (quadruples (n*g) (g^2)) := by
  rintro ⟨⟨a,b⟩,c,d⟩ h
  simp only [mem_coe,boxGrid,mem_product,seg] at h
  have hh (i : ℕ) (hi : 0 < i) (hl : i ≤ n) : i*g ∈ segmentN (n*g) :=
    seg.mpr ⟨by positivity,Nat.mul_le_mul_right _ hl⟩
  have he (i : ℕ) (hi : 0 < i) (hl : i ≤ n) : i*g ∈ roots (n*g) (g^2) (a*g) :=
    mem_filter.mpr ⟨hh i hi hl,squares_same ..⟩
  have hf : (a*g,(m+b)*g) ∈ starts (n*g) (g^2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hh a (by omega) (by omega),hh (m+b) (by omega) (by omega)⟩,
      (mul_left_inj' hp.ne').not.mpr (by omega),squares_same ..⟩
  refine mem_sigma.mpr ⟨hf,mem_filter.mpr ⟨mem_product.mpr
    ⟨he (2*m+c) (by omega) (by omega),he (3*m+d) (by omega) (by omega)⟩,?_⟩⟩
  simp only [four,separate,ne_eq,mul_left_inj' hp.ne']
  omega

theorem many_four (hp : 0 < g) (hm : 4*m ≤ n) :
    (m:ℝ)^4 ≤ total (n*g) (g^2) := by
  have h := card_le_card_of_injOn _ (four_mem hp hm) (four_injective hp m).injOn
  simp only [boxGrid,card_product,segment_card] at h
  unfold total
  rw [show (m:ℝ)^4=m*m*(m*m:ℝ) by ring]
  exact_mod_cast h

end Multiplicity

end BeyondBox.Pairs
