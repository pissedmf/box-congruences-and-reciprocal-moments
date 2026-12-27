module

public import BeyondBox.TwistRootBounds.Projective

/-!
# Exact good-prime lifting by a one-step congruence
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

open BeyondBox.TwistFrames

variable {A B : ℤ} {p k : ℕ}

private theorem step (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ disc A B)
    {m x : ℤ} (hpm : (p : ℤ) ∣ m) (hx : m ∣ f A B x) :
    ∃ y : ℤ, m * (p : ℤ) ∣ f A B y ∧ m ∣ y - x := by
  have hc : IsCoprime (p : ℤ) (deriv A x) := by
    apply coprime_of_prime hp
    intro hh
    apply hd
    rw [bezout A B x]
    exact dvd_sub (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_right (hpm.trans hx) _)
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨a, ha⟩ := hx
  let t := -v * a
  have hh : (p : ℤ) ∣ a + t * deriv A x := by
    refine ⟨u * a, ?_⟩
    unfold t
    linear_combination -a * huv
  have hz : (p : ℤ) ∣ a + t * deriv A x + m * t ^ 2 * (3 * x + m * t) :=
    dvd_add hh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm _) _)
  refine ⟨x + m * t, ?_, by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  have he : f A B (x + m * t) = m * (a + t * deriv A x + m * t ^ 2 * (3 * x + m * t)) := by
    unfold f at ha
    unfold f deriv
    linear_combination ha
  rw [he]
  exact mul_dvd_mul_left m hz

private theorem lift_root (hp : p.Prime) (hk : 0 < k) (hd : ¬ (p : ℤ) ∣ disc A B)
    {x : ℤ} (hx : (p : ℤ) ∣ f A B x) :
    ∃ y : ℤ, (p : ℤ) ^ k ∣ f A B y ∧ (p : ℤ) ∣ y - x := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨x, by simpa using hx, by simp⟩
  | succ k hk ih =>
    obtain ⟨y, hy, he⟩ := ih
    have hdv : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
    obtain ⟨z, hz, hg⟩ := step hp hd hdv hy
    refine ⟨z, by rwa [pow_succ], ?_⟩
    simpa using dvd_add (hdv.trans hg) he

theorem representative {m : ℕ} {x : ℤ} (hm : 0 < m) (hx : (m : ℤ) ∣ f A B x) :
    ∃ y ∈ roots A B m, (m : ℤ) ∣ (y : ℤ) - x := by
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  let y := (x % (m : ℤ)).toNat
  have hy : (y : ℤ) = x % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')
  have hlt : y < m := by
    have : (y : ℤ) < m := hy.trans_lt (Int.emod_lt_of_pos _ hm')
    exact_mod_cast this
  have hd : (m : ℤ) ∣ (y : ℤ) - x := by
    rw [hy, Int.emod_def]
    refine ⟨-(x / (m : ℤ)), ?_⟩
    ring
  exact ⟨y, roots_mem.mpr ⟨hlt, f_congr hx hd⟩, hd⟩

theorem good_bij (hp : p.Prime) (hk : 0 < k) (hgood : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2) :
    Set.BijOn (fun x => x % p) (roots A B (p ^ k) : Set ℕ) (roots A B p : Set ℕ) := by
  have hdiv : p ∣ p ^ k := dvd_pow_self _ hk.ne'
  refine ⟨fun _ hx => reduce hp.pos hdiv hx, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨hx', hx''⟩ := roots_mem.mp hx
    obtain ⟨hy', hy''⟩ := roots_mem.mp hy
    rw [Int.natCast_pow] at hx'' hy''
    have h := good_diff (A := A) (B := B) hp hgood hx'' hy'' (Nat.modEq_iff_dvd.mp he)
    have h' : x ≡ y [MOD p ^ k] := Nat.modEq_iff_dvd.mpr (by rwa [Int.natCast_pow])
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using h'
  · intro x hx
    obtain ⟨hx', hx''⟩ := roots_mem.mp hx
    obtain ⟨z, hz, he⟩ := lift_root hp hk hgood hx''
    rw [← Int.natCast_pow] at hz
    obtain ⟨y, hy, hy'⟩ := representative (pow_pos hp.pos _) hz
    have hcast : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hdiv
    have he' : x ≡ y [MOD p] := Nat.modEq_iff_dvd.mpr (by
      simpa using dvd_add (hcast.trans hy') he)
    exact ⟨y, hy, (show y % p = x % p from he'.symm).trans (Nat.mod_eq_of_lt hx')⟩

theorem good_card (hp : p.Prime) (hk : 0 < k) (hgood : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2) :
    (rootSet A B (p ^ k)).card = 1 + (roots A B p).card := by
  rw [projective_card A B hp hk, ← pow_mul]
  exact congrArg (1 + ·) (good_bij (A := A) (B := B) hp (show 0 < k * 2 by omega)
    hgood).finsetCard_eq

end BeyondBox.TwistRootBounds
