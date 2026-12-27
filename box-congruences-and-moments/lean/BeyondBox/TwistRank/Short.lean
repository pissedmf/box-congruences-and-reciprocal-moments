module

public import BeyondBox.TwistRank.Arithmetic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Transporting the twisted coordinates to a short Weierstrass equation
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

variable {E I : Type*} [AddCommGroup E] [Fintype I] {r : ℕ} {H : Heights E}

theorem independent_transport {d : ℤ} {x y : Fin r → ℚ} (h : independent H d x y)
    (e : Fin r ≃ I) (a : I → ℤ) (n : ℕ) (hn : n ≠ 0)
    (hs : n • (∑ i, a i • H.point d (x (e.symm i)) (y (e.symm i))) = 0) :
    ∀ i, a i = 0 := by
  have he := e.sum_comp (fun i => a i • H.point d (x (e.symm i)) (y (e.symm i)))
  rw [← he] at hs
  simp only [Equiv.symm_apply_apply] at hs
  intro i
  simpa using h (a ∘ e) n hn hs (e.symm i)

namespace Cubic

variable (f : Cubic)

def shortA := 81*f.b - 27*f.a^2
def shortB := 729*f.c - 243*f.a*f.b + 54*f.a^3
def shortX (x : ℚ) := 9*x+3*f.a
def recover (x : ℚ) := (x-3*f.a)/9

@[simp] theorem recover_short (x : ℚ) : f.recover (f.shortX x) = x := by
  unfold recover shortX
  ring

theorem short_identity {d : ℤ} {x y : ℚ} (h : (d : ℚ) * y^2 = f.form x 1) :
    (d : ℚ)*(27*y)^2 = (f.shortX x)^3 + f.shortA * (f.shortX x) + f.shortB := by
  unfold shortX shortA shortB
  push_cast
  unfold form at h
  linear_combination 729*h

end Cubic

def Heights.short (H : Heights E) (f : Cubic) : Heights E where
  point := fun d x y => H.point d (f.recover x) (y/27)
  odd := by intro d x y; rw [neg_div, H.odd]
  canonical := fun d x y => H.canonical d (f.recover x) (y/27)

@[simp] theorem Heights.short_point (H : Heights E) (f : Cubic) (d : ℤ) (x y : ℚ) :
    (H.short f).point d (f.shortX x) (27*y) = H.point d x y := by
  simp [short,show (27*y)/27 = y by ring]

@[simp] theorem Heights.short_height (H : Heights E) (f : Cubic) (d : ℤ) (x y : ℚ) :
    (H.short f).canonical d (f.shortX x) (27*y) = H.canonical d x y := by
  simp [short,show (27*y)/27 = y by ring]

end BeyondBox.TwistRank
