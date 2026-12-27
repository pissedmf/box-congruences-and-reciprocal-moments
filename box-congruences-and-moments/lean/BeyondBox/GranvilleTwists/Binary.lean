module

public import BeyondBox.GranvilleTwists.Arguments
public import BeyondBox.GranvilleTwists.Mobius
public import BeyondBox.GranvilleTwists.Orbit

/-!
# The full projective symmetry family and preservation under rescaling
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Homogenisation of a polynomial of degree at most `n` in the
two usual charts. -/
def homogeneous (f : ℚ[X]) (n : ℕ) (u v : ℚ) : ℚ :=
  if v = 0 then f.coeff n * u^n else f.eval (u/v) * v^n

abbrev rationalForm (f : ℤ[X]) := f.map (Int.castRingHom ℚ)

theorem rescale (f : ℤ[X]) {n : ℕ} (hn : f.natDegree ≤ n) {u v : ℚ} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ homogeneous (rationalForm f) n u v =
      (binary f n (project u v) : ℚ) * t^n := by
  by_cases hv : v = 0
  · refine ⟨u, h.resolve_right (not_not.mpr hv), ?_⟩
    simp [homogeneous, rationalForm, project, binary, hv, coeff_map]
  · let x := u/v
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    refine ⟨v / (x.den:ℚ), div_ne_zero hv hd, ?_⟩
    rw [homogeneous, project, ite_eq_right hv, ite_eq_right hv, binary_eval f hn]
    change (rationalForm f).eval x * v^n =
      (rationalForm f).eval x * (x.den:ℚ)^n * (v/(x.den:ℚ))^n
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd]

def Scales (f : ℤ[X]) (n : ℕ) (M : Mobius) : Prop :=
  ∃ r : ℚ, r ≠ 0 ∧ ∀ u v : ℚ,
    homogeneous (rationalForm f) n (M.first u v) (M.second u v) =
    homogeneous (rationalForm f) n u v * r^2

/-- Quotient out scalar matrices by recording only the induced function
on the projective line. -/
abbrev RGroup (f : ℤ[X]) (n : ℕ) :=
  {g : Option ℚ → Option ℚ // ∃ M : Mobius, M.act = g ∧ Scales f n M}

instance (f : ℤ[X]) (n : ℕ) : Nonempty (RGroup f n) := by
  let M : Mobius := ⟨1,0,0,1,by norm_num⟩
  exact ⟨⟨M.act, M, rfl, 1, one_ne_zero, fun u v ↦ by simp [M, Mobius.first, Mobius.second]⟩⟩

variable {f : ℤ[X]} {k : ℕ}

theorem rGroup_scale (hn : f.natDegree ≤ 2*k) (g : RGroup f (2*k)) (x : Option ℚ) :
    ∃ q : ℚ, q ≠ 0 ∧ (binary f (2*k) (g.val x) : ℚ) = binary f (2*k) x * q^2 := by
  obtain ⟨M, hM, c, hc, h⟩ := g.property
  obtain ⟨t, ht, he⟩ := rescale f hn (nonsingular x)
  obtain ⟨s, hs, he'⟩ := rescale f hn (M.nonzero (nonsingular x))
  rw [project_num_den] at he
  rw [h, he] at he'
  refine ⟨t^k * c / s^k, div_ne_zero (mul_ne_zero (pow_ne_zero k ht) hc)
    (pow_ne_zero k hs), ?_⟩
  rw [← hM, Mobius.act, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 (pow_ne_zero k hs)),
    mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, ← mul_assoc]
  exact he'.symm

theorem rMove_ne (hn : f.natDegree ≤ 2*k) (g : RGroup f (2*k)) (x : RArg f (2*k)) :
    binary f (2*k) (g.val x.val) ≠ 0 := by
  obtain ⟨q, hq, he⟩ := rGroup_scale hn g x.val
  have hx : (binary f (2*k) x.val : ℚ) ≠ 0 := by exact_mod_cast x.property
  have hy : (binary f (2*k) (g.val x.val) : ℚ) ≠ 0 := by
    rw [he]
    exact mul_ne_zero hx (pow_ne_zero _ hq)
  exact_mod_cast hy

def rationalFamily (f : ℤ[X]) (k : ℕ) (hn : f.natDegree ≤ 2*k) :
    Symmetries (RArg f (2*k)) (RGroup f (2*k)) (kernel ∘ rValue f (2*k)) where
  move g x := ⟨g.val x.val, rMove_ne hn g x⟩
  preserve g x := by
    obtain ⟨q, hq, he⟩ := rGroup_scale hn g x.val
    exact (kernel_scale x.property hq he).symm
  coincidence g h hgh := by
    obtain ⟨M, hm, -⟩ := g.property
    obtain ⟨N, hn, -⟩ := h.property
    have hne : M.act ≠ N.act := by rw [hm,hn]; exact fun e ↦ hgh (Subtype.ext e)
    have hp := M.finite_agreement N hne
    rw [hm,hn] at hp
    refine (hp.preimage (Subtype.val_injective.injOn)).subset ?_
    intro x hx
    exact congrArg Subtype.val hx

end BeyondBox.GranvilleTwists
