module

public import BeyondBox.Grids.Union

/-!
# Distinct retained fractions are globally separated
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def center (d : ℕ) (l : Label) := point (l.1^d) l.2

def left (d : ℕ) (l : Label) := center d l + 2/(l.1:ℝ)^(2*d)

namespace Batch

variable (g : Batch d R) {l l' : Label}

theorem valid_label (h : l ∈ g.choices x) :
    l.1 ∈ g.S ∧ l.2 ∈ segmentN (l.1^d) ∧ (l.1^d).Coprime l.2 ∧
      center d l ∈ Set.Ico (x+1/(4*R)) (x+3/(4*R)) ∧ l.2 ∉ g.discard l.1 := by
  obtain ⟨hp,ha⟩ := attached.mp h
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp ha
  have hv := (mem_filter.mp hb).1
  have hu : ¬l.1 ∣ l.2 := fun hd => hn (mem_union_left _ (mem_filter.mpr ⟨hv,hd⟩))
  exact ⟨hp,hv,((g.valid _ hp).1.coprime_pow_of_not_dvd hu).symm,
    (mem_filter.mp hb).2,fun e => hn (mem_union_right _ e)⟩

theorem gp : 0 < g.gap := lt_of_lt_of_le (by have := g.positive; positivity) g.space

theorem distinct_grid (h : l ∈ g.choices x) (hp : l'.1 ∈ g.S) (he : l.1 ≠ l'.1) :
    g.gap ≤ |center d l - center d l'| := by
  obtain ⟨hr,hs,ha,_,ht⟩ := g.valid_label h
  have h₁ := (g.valid _ hr).1
  have h₂ := (g.valid _ hp).1
  have hd := g.degree
  have hv : ¬ l.1^d ∣ l'.1^d := by
    intro hj
    have hh := ((Nat.coprime_primes h₁ h₂).mpr he |>.pow d d).eq_one_of_dvd hj
    exact h₁.not_dvd_one (hh ▸ dvd_pow_self l.1 (by omega : d ≠ 0))
  by_contra! hu
  have hw : |((l'.1^d:ℕ):ℝ)*point (l.1^d) l.2-((l'.2:ℤ):ℝ)| ≤
      ((l'.1^d:ℕ):ℝ)*g.gap := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _))
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (l'.1^d)),← abs_mul,
      mul_sub,center,center,point,point,mul_div_cancel₀ _ (by have := h₂.pos; positivity)]
    simp [abs_of_nonneg]
  apply ht
  apply mem_biUnion.mpr
  refine ⟨l'.1,hp,?_⟩
  obtain ⟨hu',z,hz,hz',hw'⟩ := mem_filter.mp (strip hs ha hv hw)
  refine mem_filter.mpr ⟨hu',z,hz,hz'.trans ?_,hw'⟩
  rw [Nat.cast_pow,Nat.cast_pow,← mul_assoc,sq]
  have hs := g.gp
  have hz := scale_pos d
  have hg := g.positive
  gcongr
  · exact (g.bounds hr).2
  exact (g.bounds hp).2

theorem separation (h : l ∈ g.choices x) (h' : l' ∈ g.choices y) (he : l ≠ l') :
    g.gap ≤ |center d l - center d l'| := by
  by_cases hp : l.1 = l'.1
  · have hi : (l.2:ℤ) - l'.2 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show l.2 ≠ l'.2 from fun e => he (Prod.ext hp e)))
    have ha : (1:ℝ) ≤ |(l.2:ℝ)-l'.2| := by exact_mod_cast Int.one_le_abs hi
    have hm := (g.valid_label h').1
    have hu := (g.valid _ hm).1.pos
    have ht : (l'.1:ℝ)^d ≤ 100*(scale d)^2*R*g.S.card*g.X := by
      refine (g.bounds hm).2.trans ?_
      rw [sq]
      have hs := scale_one d
      have hr := g.base
      have hp := g.sp
      have hx := g.positive
      calc
        _ = 1*(scale d*1)*1*1*g.X := by ring
        _ ≤ _ := by gcongr; norm_num
    rw [center,center,point,point,hp,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (l'.1^d)),Nat.cast_pow,gap]
    exact div_le_div₀ (abs_nonneg _) ha (by positivity) ht
  exact g.distinct_grid h (g.valid_label h').1 hp

end Batch

end Grids

end Correlation

end BeyondBox.Pairs
