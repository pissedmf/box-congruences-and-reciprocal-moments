module

public import BeyondBox.Drift.Selection

/-!
# Returning from the grid to an arbitrary endpoint convention
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {p w : ℕ × ℕ}

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

open Limit

theorem direction (hp : ArcTest α s L P) : ArcTest (-α) (-(s+L)) L P := by
  constructor
  · rintro w ⟨k,hk,hl⟩
    apply hp.includes
    refine ⟨-k,?_⟩
    rw [Int.cast_neg,Set.mem_Ioo]
    constructor <;> linarith
  intro w hw
  obtain ⟨k,hk,hl⟩ := hp.excludes _ hw
  refine ⟨-k,?_⟩
  rw [Int.cast_neg,Set.mem_Icc]
  constructor <;> linarith

theorem lift (hx : 0 < X) (hy : 0 < Y) (he : T = ((q:ℝ)*α-a)*X*Y)
    (hk : a*p.1*p.2-h = q*k) :
    (h:ℝ)+height T X Y p.1 p.2 = q*(α*(p.1*p.2:ℕ)-k) := by
  have hi : (a:ℝ)*p.1*p.2-h = q*(k:ℝ) := by exact_mod_cast hk
  rw [height,he,show ((q:ℝ)*α-a)*X*Y*(p.1/X)*(p.2/Y) =
    ((q:ℝ)*α-a)*p.1*p.2 by field_simp,Nat.cast_mul]
  linarith

theorem inner (hP : ArcTest α s (c/N) P) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (ht : 0 < T) (he : T = ((q:ℝ)*α-a)*X*Y)
    (hJ : 0 < J) (hw : 2*T/J < δ*(q/N))
    (hp : p ∈ selected a q J T X Y (q*s+δ*(q/N)) ((c-2*δ)*(q/N))) :
    P (p.1*p.2) := by
  obtain ⟨hp,h,⟨k,hk⟩,hi⟩ := mem_filter.mp hp
  have hh := lift hx hy he (k:=k) (h:=h) (p:=p) hk
  obtain ⟨hl,hu⟩ := freeze hJ hx hy ht.le hp
  change (h:ℝ)+frozen J T X Y p ∈ Set.Ico _ _ at hi
  have hd := lt_trans (by positivity) hw
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply hP.includes
  refine ⟨k,?_⟩
  rw [Set.mem_Ioo]
  obtain ⟨i,j⟩ := hi
  simp only [div_eq_mul_inv] at hw hd i j hu ⊢
  constructor <;> apply (mul_lt_mul_iff_right₀ hq').mp <;> linarith only [hh,hl,hu,hw,hd,i,j]

theorem outer (hP : ArcTest α s (c/N) P) (hx : 0 < X) (hy : 0 < Y)
    (ht : 0 < T) (he : T = ((q:ℝ)*α-a)*X*Y)
    (hJ : 0 < J) (hw : 2*T/J < δ*(q/N))
    (hp : p ∈ domain 0 X 0 Y) (hv : P (p.1*p.2)) :
    p ∈ selected a q J T X Y (q*s-δ*(q/N)) ((c+2*δ)*(q/N)) := by
  obtain ⟨k,hk,hi⟩ := hP.excludes _ hv
  let h := a*p.1*p.2-q*k
  have hc : a*p.1*p.2-h = q*k := by unfold h; ring
  have hh := lift hx hy he (k:=k) (h:=h) (p:=p) hc
  refine mem_filter.mpr ⟨hp,h,⟨k,hc⟩,?_⟩
  obtain ⟨hl,hu⟩ := freeze hJ hx hy ht.le hp
  change (h:ℝ)+frozen J T X Y p ∈ Set.Ico _ _
  have hd := lt_trans (by positivity) hw
  have h₁ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) q)
  have h₂ := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) q)
  rw [Set.mem_Ico]
  simp only [div_eq_mul_inv] at hw hd h₂ hu ⊢
  constructor <;> linarith only [hw,hd,h₁,h₂,hl,hu,hh]

end Drift

end BeyondBox.Pairs
