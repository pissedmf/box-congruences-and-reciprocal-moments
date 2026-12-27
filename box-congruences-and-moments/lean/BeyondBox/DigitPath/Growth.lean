module

public import BeyondBox.DigitPath.Nested

/-!
# Growth and convergence of admissible paths
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


variable {A : Law} {v : Node} {f : ℕ → ℕ} {n j : ℕ}

theorem advance_lower (p : Frame) (hj : 1 ≤ j) :
    p.den + p.last ≤ (p.advance j).den :=
  Nat.add_le_add_right (Nat.le_mul_of_pos_left p.den hj) _

theorem advance_power (p : Frame) (hj : 1 ≤ j) :
    2 * (p.den * (p.den + p.last)) ≤
      (p.advance j).den * ((p.advance j).den + (p.advance j).last) := by
  have ha := advance_lower p hj
  change _ ≤ _ * (_ + p.den)
  calc
    _ = (p.den+p.last)*(2*p.den) := by ring
    _ ≤ _ := Nat.mul_le_mul ha (by omega)

theorem Law.Legal.power (h : A.Legal v) :
    2^v.level ≤ v.p.den * (v.p.den + v.p.last) := by
  induction h with
  | root => exact le_rfl
  | @step v h j hj ih =>
    change 2^(v.level+1) ≤ _
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (advance_power _ (mem_Icc.mp hj).1)

theorem Law.Legal.exp_lower (h : A.Legal v) : 2^v.level ≤ 2*v.p.den^2 := by
  refine h.power.trans ?_
  nlinarith [Nat.mul_le_mul_left v.p.den h.sound.last]

theorem Law.Valid.den (h : A.Valid f) (n : ℕ) :
    (rat f n).den = (cf f n).den := (cf_sound h n).reduced.2

theorem Law.Valid.den_step (h : A.Valid f) (n : ℕ) :
    (rat f n).den ≤ (rat f (n+1)).den := by
  rw [h.den, h.den, cf]
  exact (Nat.le_add_right _ _).trans (advance_lower _ (mem_Icc.mp (h n)).1)

theorem Law.Valid.den_upper (h : A.Valid f) (n : ℕ) :
    (rat f (n+1)).den ≤ (A.B n + 1)*(rat f n).den := by
  rw [h.den, h.den, cf, add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (mem_Icc.mp (h n)).2) (cf_sound h n).last

theorem Law.Valid.den_lower (h : A.Valid f) (n : ℕ) : n ≤ (rat f n).den := by
  rw [h.den]
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => exact (cf_sound h 1).pos
    | succ n =>
      change n+1+1 ≤ ((cf f (n+1)).advance (f (n+1))).den
      apply le_trans _ (advance_lower _ (mem_Icc.mp (h (n+1))).1)
      exact Nat.add_le_add ih (cf_sound h n).pos

namespace Law.Valid

theorem den_top (h : A.Valid f) :
    Tendsto (fun n => ((rat f n).den:ℝ)) atTop atTop :=
  tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun n => by exact_mod_cast h.den_lower n) tendsto_natCast_atTop_atTop

theorem first (h : A.Valid f) {X : ℝ} (hX : 1 < X) :
    ∃ n : ℕ, ((rat f n).den:ℝ) < X ∧ X ≤ ((rat f (n+1)).den:ℝ) := by
  have hh := (h.den_top.eventually (eventually_ge_atTop X)).exists
  let m := Nat.find hh
  have hm : X ≤ ((rat f m).den:ℝ) := Nat.find_spec hh
  have hn : m ≠ 0 := by
    intro he
    rw [he,h.den] at hm
    change X ≤ ((1:ℕ):ℝ) at hm
    exact hX.not_ge (by simpa using hm)
  refine ⟨m-1,?_,by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]⟩
  exact lt_of_not_ge (Nat.find_min hh (show m-1 < m by omega))

theorem avoid (h : A.Valid f) {d : ℕ} (hd : 0 < d) (b : ℤ)
    (hn : 2*d ≤ (rat f n).den) :
    1 ≤ 2 * |(d:ℝ)*value f-b| * (rat f n).den := by
  let r := rat f n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he : (r:ℝ) ≠ (b:ℝ)/d := by
    intro hh
    have hh' := smaller_den hd hh
    change 2*d ≤ r.den at hn
    omega
  have h₀ := separation hd he
  have h₁ : |(r:ℝ)-value f| * (d*r.den) ≤ 1/2 := by
    rw [abs_sub_comm]
    refine (mul_le_mul_of_nonneg_right (h.approx n) (by positivity : 0 ≤ (d:ℝ)*r.den)).trans ?_
    change 1 / (r.den:ℝ)^2 * (d*r.den) ≤ 1/2
    field_simp
    rw [Nat.mul_comm] at hn
    exact_mod_cast hn
  have h₂ : |value f - b/d| * (d*r.den) = |(d:ℝ)*value f-b| * r.den := by
    rw [← mul_assoc,← abs_of_pos hd',← abs_mul,abs_of_pos hd',sub_mul,
      div_mul_cancel₀ _ hd'.ne',mul_comm (value f)]
  have hh := h₀.trans (mul_le_mul_of_nonneg_right
    (abs_sub_le _ (value f) _) (by positivity))
  rw [add_mul,h₂] at hh
  change 1 ≤ 2 * |(d:ℝ)*value f-b| * r.den
  linarith

theorem irrational (h : A.Valid f) : Irrational (value f) := by
  rintro ⟨r,hr⟩
  have ht := h.avoid r.den_pos r.num (h.den_lower (2*r.den))
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [← hr,Rat.cast_def,mul_div_cancel₀ _ hq.ne',sub_self,abs_zero,mul_zero,zero_mul] at ht
  exact one_pos.not_ge ht

end Law.Valid

/-- Every valid path admits rational approximations with an explicit binary error. -/
theorem Law.Valid.precision {A : Law} {f : ℕ → ℕ} (h : A.Valid f) (m : ℕ) :
    |value f - (rat f (m+1):ℝ)| ≤ (1/2:ℝ)^m := by
  have hp (n : ℕ) : 2^n ≤ (cf f n).den * ((cf f n).den + (cf f n).last) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ ih).trans (advance_power _ (mem_Icc.mp (h n)).1)
  have hu : 2^m ≤ (rat f (m+1)).den^2 := by
    rw [h.den]
    have hi := hp (m+1)
    rw [pow_succ] at hi
    have hh := Nat.mul_le_mul_left (cf f (m+1)).den (cf_sound h (m+1)).last
    nlinarith
  apply (h.approx _).trans
  rw [div_pow,one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hu)

end BeyondBox.DigitPath
