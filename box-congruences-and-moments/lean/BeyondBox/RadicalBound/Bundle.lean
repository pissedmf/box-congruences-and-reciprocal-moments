module

public import BoxMoments.Birational.Generators

/-!
# Calculus of logarithmic heights on a common open
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open BoxMoments.Birational BoxMoments.Sections

variable {Ω I J : Type*} {T : Theory Ω I} {f g : Ω → ℝ}

/-- A metrized divisor on the chosen open with specified logarithmic
height. The local frames and the divisor class are retained. -/
structure Bundle (T : Theory Ω I) (f : Ω → ℝ) where
  divisor : I → ℤ
  metric : Ω → Frame
  represents : T.represents divisor metric
  reads : ∀ z, total (metric z) = f z

namespace Bundle

def add (a : Bundle T f) (b : Bundle T g) : Bundle T (fun z => f z + g z) where
  divisor := a.divisor + b.divisor
  metric := a.metric + b.metric
  represents := T.tensor a.represents b.represents
  reads z := by rw [Pi.add_apply, map_add, a.reads, b.reads]

def sum [Fintype J] {h : J → Ω → ℝ} (a : ∀ j, Bundle T (h j)) :
    Bundle T (fun z => ∑ j, h j z) where
  divisor := ∑ j, (a j).divisor
  metric := ∑ j, (a j).metric
  represents := T.sum _ _ (fun j => (a j).represents)
  reads z := by
    have he : (∑ j, (a j).metric) z = ∑ j, (a j).metric z :=
      map_sum (Pi.evalAddMonoidHom (fun _ : Ω => Frame) z) (fun j => (a j).metric) univ
    rw [he, map_sum]
    exact sum_congr rfl fun i _ => (a i).reads z

def multiple (m : ℤ) (a : Bundle T f) : Bundle T (fun z => (m : ℝ) * f z) where
  divisor := m • a.divisor
  metric := fun z => (m : ℝ) • a.metric z
  represents := by
    cases m with
    | ofNat n => simpa using T.power a.represents n
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
      simp only [neg_smul, natCast_zsmul, Int.cast_neg, Int.cast_natCast]
      have he : (fun z => -((n + 1 : ℕ) : ℝ) • a.metric z) =
          -(fun z => ((n + 1 : ℕ) : ℝ) • a.metric z) := by
        funext z
        exact neg_smul ((n + 1 : ℕ) : ℝ) (a.metric z)
      rw [he]
      exact T.dual (T.power a.represents (n + 1))
  reads z := by rw [map_smul, a.reads, smul_eq_mul]

def ofSection (S : Section Ω) (d : I → ℤ) (h : T.represents d S.frame) :
    Bundle T S.effective.height where
  divisor := d
  metric := S.frame
  represents := h
  reads z := total_effective S.effective z

theorem upper (a : Bundle T f) (b : Bundle T g) (h : a.divisor = b.divisor) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, f z ≤ g z + B := by
  have hd := a.represents
  rw [h] at hd
  obtain ⟨B, hB, he⟩ := (T.compare hd b.represents).upper
  exact ⟨B, hB, fun z => by simpa only [Function.comp_apply, a.reads, b.reads] using he z⟩

end Bundle

end BeyondBox.RadicalBound
