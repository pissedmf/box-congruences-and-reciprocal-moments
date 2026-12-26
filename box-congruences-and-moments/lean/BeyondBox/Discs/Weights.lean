module

public import BeyondBox.Discs.Charts
public import BeyondBox.Discs.Estimate

/-!
# Controls on all marked functions

The weight Q is added to the zero mark only. Even for the selected
discs the mass of the original marks stays bounded independently
of the sequence index.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

variable {γ C Q δ : ℝ}

structure Marks where
  I : Type
  [finite : Fintype I]
  D : Kernel I
  o : I
  b : I
  separate : D.atDepth o b 1 = 0
  w : I → ℝ
  pos : ∀ i, 0 < w i
  a : I → ℝ
  divisor : ∑ i, a i = 0

attribute [instance] Marks.finite

namespace Marks

variable (M : Marks)

def heavy (Q : ℝ) (i : M.I) := M.w i + if i = M.o then Q else 0

theorem heavy_ge (hQ : 0 < Q) (i : M.I) : M.w i ≤ M.heavy Q i :=
  le_add_of_nonneg_right (by split <;> linarith)

theorem heavy_mass (hQ : 0 < Q) (i : M.I) (hr : 0 ≤ r) :
    M.D.mass M.w i r ≤ M.D.mass (M.heavy Q) i r :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (M.heavy_ge hQ j) (M.D.bounds i j r hr).1

theorem total (Q : ℝ) : ∑ i, M.heavy Q i = Q + ∑ i, M.w i := by
  simp [heavy,sum_add_distrib,add_comm]

abbrev value := M.D.variation M.a M.o 1

structure Disc (M : Marks) where
  i : M.I
  depth : ℝ
  nn : 0 ≤ depth

def zero : M.Disc := ⟨M.o,0,le_rfl⟩

variable {M}

def Disc.cost (d : M.Disc) := M.D.mass M.w d.i d.depth
def Disc.change (d : M.Disc) := M.D.variation M.a d.i d.depth
def Disc.loss (d : M.Disc) := M.D.atDepth d.i M.b d.depth

theorem Disc.abs_le (d : M.Disc) (v : M.I → ℝ) (h : ∀ i, |v i| ≤ C * M.w i) :
    |M.D.variation v d.i d.depth| ≤ C * d.cost := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Disc.cost,Kernel.mass,mul_sum]
  apply sum_le_sum
  intro j _
  have hv := (M.D.bounds d.i j _ d.nn).1
  rw [abs_mul,abs_of_nonneg hv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) hv

theorem pick (hC : ∑ j, M.w j ≤ C) (hQ : 0 < Q) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hx : γ < x) (hg : (Q+C)*(γ+δ) < Q*x) (hf : x ≤ M.value) :
    ∃ d : M.Disc, d.cost ≤ Q+C ∧ d.change + γ*d.loss < -δ := by
  have hh (i) := (M.pos i).trans_le (M.heavy_ge hQ i)
  have hl : Q ≤ M.heavy Q M.o := by simpa [heavy] using (M.pos M.o).le
  have hu : ∑ i, M.heavy Q i ≤ Q+C := (M.total _).trans_le (by gcongr)
  obtain ⟨i,r,hr,h,h'⟩ := Kernel.find_disc hh _ M.divisor M.separate hγ hδ.le hx hl hu hg hf
  exact ⟨⟨i,r,hr⟩,(M.heavy_mass hQ _ hr).trans h,h'⟩

end Marks

end BeyondBox.Discs
