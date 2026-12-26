module

public import BeyondBox.Drift.Exceptional

/-!
# Counting the grid points in one moving band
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

def mesh (J : ℕ) := segmentN J ×ˢ segmentN J

def lit (J : ℕ) (T t L : ℝ) (h : ℤ) (p : ℕ × ℕ) :=
  (h:ℝ)+height T J J p.1 p.2 ∈ Set.Ico t (t+L)

def samples (J : ℕ) (T t L : ℝ) (h : ℤ) := (mesh J).filter (lit J T t L h)

theorem short_rows (J : ℕ) (hz : 0 ≤ z) :
    (((segmentN J).filter (fun i : ℕ => (i:ℝ) ≤ J*z)).card:ℝ) ≤ J*z := by
  have hi : (segmentN J).filter (fun i : ℕ => (i:ℝ) ≤ J*z) ⊆ segmentN ⌊J*z⌋₊ := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,Nat.le_floor he⟩
  have hc := card_le_card hi
  rw [segment_card] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem samples_le (hJ : 0 < J) (hh : Split T L z) (t : ℝ) (h : ℤ) :
    ((samples J T t L h).card:ℝ) ≤ J + 3*(J:ℝ)*z*J := by
  have hp : (0:ℝ)<J := by exact_mod_cast hJ
  rw [samples,mesh,← sum_boole,sum_product]
  have hu : ((segmentN J).card:ℝ) = J := by rw [segment_card]
  conv_rhs => lhs; rw [← hu]
  apply aggregate (X:=J) (w:=fun _ => 1) (fun _ => zero_le_one) hh.pos hp
  · simp [segment_card]
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using short_rows J hh.pos.le
  · intro i _
    rw [sum_boole,mul_one]
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (by rw [hu]; linarith)
  intro i hi he
  rw [sum_boole,mul_one]
  have hb (v : ℕ) (hv : lit J T t L h (i,v)) :
      band T J J (t-h) L i v := by
    obtain ⟨hl,hr⟩ := hv
    change t ≤ (h:ℝ)+height T J J i v at hl
    change (h:ℝ)+height T J J i v < t+L at hr
    exact ⟨by linarith,by linarith [hh.width]⟩
  have hz := hh.pos
  have hi' : (i:ℝ) ≤ J := by exact_mod_cast (mem_Icc.mp hi).2
  have hx := line (s:=(segmentN J).filter (fun v => lit J T t L h (i,v)))
    (m:=1) (by decide) (by positivity : (0:ℝ) ≤ 2*J*z)
    (fun _ _ _ _ => by simp) (fun v hv w hw => hh.diameter hp hp hi' he
      (hb _ (mem_filter.mp hv).2) (hb _ (mem_filter.mp hw).2))
  simpa using hx

end Drift

end BeyondBox.Pairs
