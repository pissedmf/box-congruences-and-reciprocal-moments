module

public import BeyondBox.MarkedComparison.WeightedBV
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The affine progression is one reduced residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- Simultaneous divisibility by the selected squarefree modulus imposes
one reduced congruence class, also for negative shifts and modulus 1. -/
theorem affine_class {d e : ℕ} {s : ℤ} (hc : e.Coprime (d*s.natAbs)) :
    ∃ a : ℤ, IsCoprime (e : ℤ) a ∧ ∀ p : ℕ, bad d s e p ↔ (e : ℤ) ∣ (p:ℤ) - a := by
  obtain ⟨hd, hs⟩ := Nat.coprime_mul_iff_right.mp hc
  have h := hd.isCoprime
  have hg : IsCoprime (e : ℤ) s := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact hs
  obtain ⟨u,v,hv⟩ := hg
  obtain ⟨a,b,hb⟩ := h
  let r : ℤ := -b*s
  have hr : (d : ℤ)*r+s = (e:ℤ)*(a*s) := by
    calc
      _ = (e:ℤ)*(a*s) + (1 - (a*e+b*d)) * s := by unfold r; ring
      _ = _ := by rw [hb]; ring
  refine ⟨r,⟨u+v*(a*s), -v*d, ?_⟩, fun p => ?_⟩
  · calc
      _ = u*e + v*(e*(a*s) - d*r) := by ring
      _ = _ := by rw [← hr, add_sub_cancel_left]; exact hv
  · have he : shift s (d*p) = (d:ℤ)*(p-r) + (e:ℤ)*(a*s) := by
      rw [shift, Nat.cast_mul, ← hr]
      ring
    rw [bad, he, dvd_add_left (dvd_mul_right _ _)]
    exact ⟨hd.isCoprime.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

def primeClass (e : ℕ) (a : ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ (e : ℤ) ∣ (p:ℤ) - a then 1 else 0

/-- Ordinary class-by-class majorants for the maximal theta theorem,
together with a uniform prime number theorem error. -/
structure MaximalTheta (r N : ℕ) (B : ℝ) where
  err : ℕ → ℝ
  pnt : ℝ
  pos : 0 ≤ pnt
  nonneg : ∀ e, 0 ≤ err e
  total : ∑ e ∈ Icc 1 N, (err e + pnt / e.totient) ≤ ((r:ℝ)*B/2) * Real.log 2
  mass : ∀ t ≤ 2*r, |weightedPrefix primeTest t - (t:ℝ)| ≤ pnt
  classBound : ∀ e ∈ Icc 1 N, ∀ a : ℤ, IsCoprime (e:ℤ) a → ∀ t ≤ 2*r,
    |weightedPrefix (primeClass e a) t - (t:ℝ) / e.totient| ≤ err e

def MaximalTheta.affine {r N : ℕ} {B : ℝ} (H : MaximalTheta r N B)
    (s : ℤ) : ThetaInput s r N B where
  err := H.err
  pnt := H.pnt
  pos := H.pos
  nonneg := H.nonneg
  total := H.total
  mass := H.mass
  classBound := by
    intro d _ e he t ht
    obtain ⟨a,ha,he'⟩ := affine_class (mem_filter.mp he).2
    have hv : classTest d s e = primeClass e a := by
      funext p
      simp only [classTest,primeClass,he' p]
    rw [hv]
    exact H.classBound _ (mem_filter.mp he).1 a ha _ ht

theorem MaximalTheta.prefixes {r N : ℕ} {B : ℝ} (H : MaximalTheta r N B) (s : ℤ) :
    PrefixBV s r N B :=
  (H.affine s).prefixes

end BeyondBox.MarkedComparison
