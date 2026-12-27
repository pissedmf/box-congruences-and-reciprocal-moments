module

public import BeyondBox.GranvilleCount.UnitCharts
public import BeyondBox.GranvilleCount.Places

/-!
# The positive indices of the local law
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {f : ℤ[X]} {p n h s : ℕ}

theorem pos_square (hh : 0 < h) : 0 < 2*h := by omega

theorem place_nonzero (hp : p.Prime) (h : ℕ) : NeZero (p^(2*h)) :=
  ⟨pow_ne_zero _ hp.ne_zero⟩

theorem lineA_exact (f : ℤ[X]) (hp : p.Prime) (hh : 0 < h) :
    lineA f p h * ((p:ℝ)^h)^2 = (modRoots f (p^(2*h))).card := by
  let _ := place_nonzero hp h
  have he : classSet (lineSystem.c (p^(2*h)))
      (event (fun x ↦ f.eval x) (fun _ ↦ 1) p h) = modRoots f (p^(2*h)) := by
    ext z
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
    have hper := (line_compatible f).periodic p h
    rw [place_pos p hh] at hper
    change lineSystem.c (p^(2*h)) x ∈ _ ↔ _
    rw [classSet_mem hper, cast_modRoots hp]
    simp only [event, Nat.coprime_one_left_iff, and_true,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [lineA,probability,place_pos p hh,line_prob,he,
    Nat.cast_pow, mul_comm 2 h,pow_mul (p:ℝ) h 2, div_mul_cancel₀ _ (by positivity)]

theorem primitive_iff (hp : p.Prime) (hs : 0 < s) (x : Vector) :
    (content x).Coprime p ↔ IsUnit (x.1:ZMod (p^s)) ∨ IsUnit (x.2:ZMod (p^s)) := by
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,dvd_content,unit_iff_down hp hs,
    unit_iff_down hp hs,map_intCast,map_intCast,ne_eq,ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  tauto

theorem planeA_at (f : ℤ[X]) (n : ℕ) (hp : p.Prime) (hh : 0 < h) :
    let _ := place_nonzero hp h
    planeA f n p h = ((primitiveRoots f n (p^(2*h))).card:ℝ) / ((p:ℝ)^(2*h))^2 := by
  let _ := place_nonzero hp h
  have he : classSet (planeSystem.c (p^(2*h))) (event (formZ f n) content p h) =
      primitiveRoots f n (p^(2*h)) := by
    ext z
    obtain ⟨x,rfl⟩ := planeSystem.onto _ z
    have hper := (plane_compatible f n).periodic p h
    rw [place_pos p hh] at hper
    rw [classSet_mem hper, primitiveRoots,mem_filter,and_iff_right (mem_univ _),
      event, primitive_iff hp (pos_square hh)]
    refine and_congr ?_ Iff.rfl
    change _ ↔ form f n (x.1:ZMod (p^(2*h))) (x.2:ZMod (p^(2*h))) = 0
    rw [← form_cast f n x,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  rw [planeA,probability,place_pos p hh,plane_prob,he,Nat.cast_pow]

theorem totient_ratio (hp : p.Prime) (hs : 0 < s) :
    ((p^s).totient:ℝ) / (p:ℝ)^s = 1 - 1/(p:ℝ) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos,
    Nat.cast_one, pow_succ]
  field_simp

theorem planeA_exact (hd : f.natDegree ≤ n) (hp : p.Prime) (hh : 0 < h) :
    planeA f n p h * ((p:ℝ)^h)^2 = (((modRoots f (p^(2*h))).card:ℝ) +
      ((modRoots (turn f n) (p^(2*h))).filter fun z ↦ ¬ IsUnit z).card) * (1 - 1/(p:ℝ)) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  let _ := place_nonzero hp h
  have e : ((p:ℝ)^h)^2 = (p:ℝ)^(2*h) := by rw [← pow_mul, mul_comm h 2]
  rw [planeA_at f n hp hh,primitiveRoots_card hd,Nat.cast_mul,Nat.cast_add,
    ← totient_ratio hp (pos_square hh), e]
  field_simp
  rw [mul_comm _ (((p^(2*h)).totient):ℝ)]
  congr 4
  ext
  simp only [mem_filter]

end BeyondBox.GranvilleCount
