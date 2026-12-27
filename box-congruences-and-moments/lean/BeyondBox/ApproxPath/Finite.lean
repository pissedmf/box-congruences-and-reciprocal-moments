module

public import BeyondBox.ApproxPath.Profile

/-!
# Rational finite tests representing the power-scale lists
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- A common positive denominator encodes the four rational exponents. -/
structure Recipe where
  p : Profile
  den : ℕ
  hd : 0 < den
  a : ℕ
  b : ℕ
  g : ℕ
  c : ℕ
  ha : p.a = (a:ℝ)/den
  hb : p.b = (b:ℝ)/den
  hg : p.g = (g:ℝ)/den
  hc : p.c = (c:ℝ)/den

namespace Recipe

variable (r : Recipe)

def integerBand (q i : ℕ) := (Icc 1 (q^3)).filter fun x => q^i ≤ x^r.den

def predQ (q x y z : ℕ) : ℚ := (x:ℚ)*y*z/q

def errorQ (q a x y z : ℕ) : ℚ :=
  (F q a (initial x) (initial y) (initial z) : ℚ) - predQ q x y z

def raw (q : ℕ) := (units q).filter fun a =>
  ∃ x ∈ r.integerBand q r.a, ∃ y ∈ r.integerBand q r.a, ∃ z ∈ r.integerBand q r.b,
    (predQ q x y z)^r.den < |errorQ q a x y z|^r.den * (q:ℚ)^r.g

def cap (q : ℕ) :=
  if (r.raw q).card^r.den ≤ q^r.c then r.raw q else ∅

theorem band_eq (q i : ℕ) :
    r.integerBand q i = band (q^3) ((q:ℝ)^((i:ℝ)/r.den)) := by
  ext x
  simp only [integerBand,band,mem_filter]
  rw [frac_le (by positivity) (by positivity) r.hd i]
  norm_cast

theorem error_iff {q : ℕ} (hq : 0 < q) (a x y z : ℕ) :
    (predQ q x y z)^r.den < |errorQ q a x y z|^r.den * (q:ℚ)^r.g ↔
      (q:ℝ)^(-r.p.g)*D q x y z < |error q a x y z| := by
  rw [← Rat.cast_lt (K:=ℝ)]
  have hD : (predQ q x y z:ℝ) = D q x y z := by
    unfold predQ D
    norm_num
  have hE : (errorQ q a x y z:ℝ) = error q a x y z := by
    unfold errorQ error
    rw [Rat.cast_sub,hD,Rat.cast_natCast]
  have hp : 0 ≤ D q x y z := by unfold D; positivity
  rw [Rat.cast_pow,hD,Rat.cast_mul,Rat.cast_pow,Rat.cast_abs,hE,Rat.cast_pow,
    Rat.cast_natCast,r.hg,Real.rpow_neg (by positivity),inv_mul_lt_iff₀ (by positivity),
    ← pow_lt_pow_iff_left₀ hp (by positivity) r.hd.ne',mul_pow,
    rpow_pow_frac (by positivity) r.hd,Real.rpow_natCast,mul_comm ((q:ℝ)^r.g)]

theorem raw_eq {q : ℕ} (hq : 0 < q) : r.raw q = r.p.raw q := by
  ext a
  simp only [raw,mem_filter,Profile.raw,listed,r.band_eq,r.error_iff hq,r.ha,r.hb]

theorem cap_eq {q : ℕ} (hq : 0 < q) : r.cap q = r.p.cap q := by
  have he : ((r.raw q).card:ℝ) ≤ (q:ℝ)^r.p.c ↔ (r.raw q).card^r.den ≤ q^r.c := by
    rw [r.hc,le_frac (by positivity) (by positivity) r.hd]
    norm_cast
  unfold cap Profile.cap
  rw [← r.raw_eq hq]
  simp only [he]

theorem reps {q a : ℕ} (ha : a ∈ r.cap q) : a ∈ units q := by
  rw [cap] at ha
  split at ha
  · exact (mem_filter.mp ha).1
  simp at ha

theorem count {q : ℕ} (hq : 0 < q) :
    ((r.cap q).card:ℝ) ≤ (q:ℝ)^r.p.c := by
  rw [r.cap_eq hq]
  exact r.p.cap_bound q

theorem cap_eventually (hb : BiasBound) (hv : VarBound) :
    ∀ᶠ q : ℕ in atTop, r.cap q = r.p.raw q := by
  filter_upwards [r.p.cap_eventually hb hv,eventually_gt_atTop (0:ℕ)] with q hh hq
  exact (r.cap_eq hq).trans hh

end Recipe

def fourProfile : Profile where
  a := 0.613
  b := 0.226
  g := 0.001
  c := 0.554
  hb := by norm_num
  ha := by norm_num
  hlong := by norm_num
  hg := by norm_num
  hshort := by norm_num
  room := by norm_num

def fourRecipe : Recipe where
  p := fourProfile
  den := 1000
  hd := by decide
  a := 613
  b := 226
  g := 1
  c := 554
  ha := by norm_num [fourProfile]
  hb := by norm_num [fourProfile]
  hg := by norm_num [fourProfile]
  hc := by norm_num [fourProfile]

def fullProfile (k : ℕ) : Profile where
  a := 1/2 + 1/((k:ℝ)+4)
  b := 1/((k:ℝ)+4)
  g := 1/(10*((k:ℝ)+4))
  c := 1-2/((k:ℝ)+4)
  hb := by positivity
  ha := by linarith
  hlong := by linarith [show 0 < 1/((k:ℝ)+4) by positivity]
  hg := by positivity
  hshort := by field_simp; linarith [Nat.cast_nonneg (α:=ℝ) k]
  room := by field_simp; linarith

def fullRecipe (k : ℕ) : Recipe where
  p := fullProfile k
  den := 10*(k+4)
  hd := by positivity
  a := 5*(k+4)+10
  b := 10
  g := 1
  c := 10*k+20
  ha := by simp only [fullProfile]; push_cast; field_simp; ring
  hb := by simp only [fullProfile]; push_cast; field_simp
  hg := by simp only [fullProfile]; push_cast; rfl
  hc := by simp only [fullProfile]; push_cast; field_simp; ring

end BeyondBox.ApproxPath
