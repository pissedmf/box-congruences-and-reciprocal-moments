module

public import BeyondBox.GranvilleCount.Events
public import BeyondBox.GranvilleCount.Rules

/-!
# Exact local probabilities, including the primitive baseline
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

def lineA (f : ℤ[X]) := probability lineSystem (fun x ↦ f.eval x) (fun _ ↦ 1)
def planeA (f : ℤ[X]) (n : ℕ) := probability planeSystem (formZ f n) content

theorem line_compatible (f : ℤ[X]) :
    Compatible lineSystem (fun x ↦ f.eval x) (fun _ ↦ 1) :=
  ⟨fun q _ _ he ↦ eval_congr f q he, fun _ _ _ _ ↦ rfl⟩

theorem plane_compatible (f : ℤ[X]) (n : ℕ) : Compatible planeSystem (formZ f n) content :=
  ⟨fun q _ _ he ↦ form_congr f n q he, fun _ _ _ he ↦ content_congr he⟩

theorem line_prob {q : ℕ} [NeZero q] (P : ℤ → Prop) :
    lineSystem.prob q P = ((classSet (lineSystem.c q) P).card:ℝ) / q := by
  have h : lineSystem.prob q P = fraction (classSet (lineSystem.c q) P) :=
    lineSystem.prob_eq q P
  rw [h, fraction, ZMod.card]

theorem pair_card (q : ℕ) [NeZero q] : Fintype.card (Residue q) = q^2 := by
  change Fintype.card (ZMod q × ZMod q) = _
  rw [Fintype.card_prod, ZMod.card, sq]

theorem plane_prob {q : ℕ} [NeZero q] (P : Vector → Prop) :
    planeSystem.prob q P = ((classSet (planeSystem.c q) P).card:ℝ) / (q:ℝ)^2 := by
  have h : planeSystem.prob q P = fraction (classSet (planeSystem.c q) P) :=
    planeSystem.prob_eq q P
  rw [h, fraction, pair_card, Nat.cast_pow]

theorem line_base (f : ℤ[X]) (p : ℕ) (hp : p.Prime) : lineA f p 0 = 1 := by
  have he : event (fun x ↦ f.eval x) (fun _ ↦ 1) p 0 = fun _ ↦ True := by
    funext x
    simp [event]
  rw [lineA,probability,place_zero,he,lineSystem.prob_true p hp.ne_zero]

theorem reduce_eq_zero {p : ℕ} {v : Vector} : reduce p v = 0 ↔ p ∣ content v := by
  rw [dvd_content, reduce, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem plane_base (f : ℤ[X]) (n p : ℕ) (hp : p.Prime) :
    planeA f n p 0 = 1 - 1/(p:ℝ)^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : classSet (planeSystem.c p) (event (formZ f n) content p 0) =
      (univ : Finset (Residue p)).erase 0 := by
    ext z
    obtain ⟨x,rfl⟩ := planeSystem.onto p z
    have h := (plane_compatible f n).periodic p 0
    rw [place_zero] at h
    rw [classSet_mem h, mem_erase, and_iff_left (mem_univ _)]
    change event (formZ f n) content p 0 x ↔ reduce p x ≠ 0
    simp only [event, mul_zero, pow_zero, one_dvd, true_and, ne_eq, reduce_eq_zero]
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [planeA, probability, place_zero, plane_prob, he, card_erase_of_mem
    (mem_univ _), card_univ, pair_card, Nat.cast_sub (by exact pow_pos hp.pos 2)]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  push_cast
  rw [sub_div, div_self (by positivity)]

theorem base_half {p : ℕ} (hp : p.Prime) : (1:ℝ)/2 ≤ 1 - 1/(p:ℝ)^2 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 4) (show 4 ≤ (p:ℝ)^2 by nlinarith)]

theorem power_natAbs {x : ℤ} {u : ℕ} :
    u^2 ∣ x.natAbs ↔ (u:ℤ)^2 ∣ x := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]

theorem line_local (f : ℤ[X]) : LineLocal f (lineA f) := by
  intro m k h
  let _ := modulus_nonzero h
  have hd : (m*k)^2 ∣ modulus m k := dvd_mul_left _ _
  have he := (line_compatible f).disintegrate h (modulus_nonzero h).out hd
  have hr : (fun x ↦ (m*k)^2 ∣ (f.eval x).natAbs ∧ Nat.Coprime 1 (modulus m k)) =
      rule .all (fun x ↦ f.eval x) m k := by
    funext x
    simp [rule, Part.test,power_natAbs]
  rw [line_prob,hr] at he
  exact he

theorem plane_local (f : ℤ[X]) (n : ℕ) : PlaneLocal f n (planeA f n) := by
  intro m k h
  let _ := modulus_nonzero h
  have hd : (m*k)^2 ∣ modulus m k := dvd_mul_left _ _
  have he := (plane_compatible f n).disintegrate h (modulus_nonzero h).out hd
  rw [plane_prob] at he
  simpa only [primitiveClasses, rule, planeA, Part.test, true_and, power_natAbs] using! he

end BeyondBox.GranvilleCount
