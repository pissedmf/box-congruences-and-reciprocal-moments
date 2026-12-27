module

public import BeyondBox.AdjacentWeights.Scale

/-!
# The first, second and fourth moments of a common choice of signs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
/-- Recursion on the last frequency. This keeps the common sign vector
explicit and avoids any measurability requirements. -/
def setSign (i : ℕ) (t : ℝ) (e : ℕ → ℝ) (j : ℕ) := if j = i then t else e j

def avg : ℕ → ((ℕ → ℝ) → ℝ) → ℝ
  | 0, f => f (fun _ => 1)
  | n+1, f => (avg n (fun e => f (setSign (n+1) 1 e)) +
      avg n (fun e => f (setSign (n+1) (-1) e))) / 2

variable {n : ℕ} {f g : (ℕ → ℝ) → ℝ}

theorem avg_const (n : ℕ) (a : ℝ) : avg n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih]; ring

theorem avg_add (n : ℕ) (f g : (ℕ → ℝ) → ℝ) :
    avg n (fun e => f e + g e) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,avg,ih,ih]
    ring

theorem avg_mul (n : ℕ) (a : ℝ) (f : (ℕ → ℝ) → ℝ) :
    avg n (fun e => a * f e) = a * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,ih,ih]
    ring

theorem avg_sum {α : Type*} (n : ℕ) (s : Finset α) (d : α → (ℕ → ℝ) → ℝ) :
    avg n (fun e => ∑ j ∈ s, d j e) = ∑ j ∈ s, avg n (d j) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s hi ih => simp only [sum_insert hi,avg_add,ih]

theorem avg_mono (n : ℕ) (h : ∀ e, f e ≤ g e) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [avg,avg]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))) (by norm_num)

theorem avg_witness (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ avg n f ≤ f e := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => 1,fun _ => Or.inl rfl,le_rfl⟩
  | succ n ih =>
    rw [avg]
    rcases le_total (avg n (fun e => f (setSign (n+1) 1 e)))
        (avg n (fun e => f (setSign (n+1) (-1) e))) with h|h
    · obtain ⟨e,he,hh⟩ := ih (fun e => f (setSign (n+1) (-1) e))
      refine ⟨setSign (n+1) (-1) e,?_,by linarith⟩
      intro i
      unfold setSign
      split
      · exact Or.inr rfl
      exact he _
    obtain ⟨e,he,hh⟩ := ih (fun e => f (setSign (n+1) 1 e))
    refine ⟨setSign (n+1) 1 e,?_,by linarith⟩
    intro i
    unfold setSign
    split
    · exact Or.inl rfl
    exact he _

theorem avg_step (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    avg (n+1) f = avg n (fun e =>
      (1/2) * (f (setSign (n+1) 1 e) + f (setSign (n+1) (-1) e))) := by
  rw [avg,avg_mul,avg_add]
  ring

end

section
open Real

def form (n : ℕ) (d e : ℕ → ℝ) := ∑ k ∈ Icc 1 n, e k * d k

def mass (n : ℕ) (d : ℕ → ℝ) := ∑ k ∈ Icc 1 n, d k ^ 2

theorem form_succ (n : ℕ) (d e : ℕ → ℝ) (a : ℝ) :
    form (n+1) d (setSign (n+1) a e) = form n d e + a * d (n+1) := by
  rw [form,sum_Icc_succ_top (by omega : 1 ≤ n+1),form]
  have h : setSign (n+1) a e (n+1) = a := ite_eq_left rfl
  rw [h]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [setSign,ite_eq_right (by have := mem_Icc.mp hk; omega)]

theorem mass_succ (n : ℕ) (d : ℕ → ℝ) :
    mass (n+1) d = mass n d + d (n+1)^2 := by
  rw [mass,sum_Icc_succ_top (by omega : 1 ≤ n+1),mass]

theorem second (n : ℕ) (d : ℕ → ℝ) : avg n (fun e => form n d e ^ 2) = mass n d := by
  induction n with
  | zero => simp [form,mass,avg]
  | succ n ih =>
    rw [avg_step,mass_succ]
    calc
      _ = avg n (fun e => form n d e ^ 2 + d (n+1)^2) := by
        apply congrArg (avg n)
        funext e
        rw [form_succ,form_succ]
        ring
      _ = _ := by rw [avg_add,ih,avg_const]

theorem fourth (n : ℕ) (d : ℕ → ℝ) :
    avg n (fun e => form n d e ^ 4) ≤ 3 * mass n d ^ 2 := by
  induction n with
  | zero => simp [form,mass,avg]
  | succ n ih =>
    rw [avg_step,mass_succ]
    calc
      _ = avg n (fun e => form n d e ^ 4 + 6 * d (n+1)^2 * form n d e ^ 2 + d (n+1)^4) := by
        apply congrArg (avg n)
        funext e
        rw [form_succ,form_succ]
        ring
      _ ≤ _ := by
        rw [avg_add,avg_add,avg_mul,second,avg_const]
        linarith [show 0 ≤ d (n+1)^4 by positivity]

private theorem polynomial (x M : ℝ) (hm : 0 ≤ M) :
    9 * M^2 * x^2 ≤ 27 * M^3 * |x| + x^4 := by
  rcases le_total |x| (3*M) with h|h
  · have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 9 * M^2 * |x| by positivity)
    rw [mul_assoc,← sq,sq_abs] at he
    linarith [show 0 ≤ x^4 by positivity]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg x)
  rw [sq_abs] at he
  linarith [show 0 ≤ 27 * M^3 * |x| by positivity]

theorem first (n : ℕ) (d : ℕ → ℝ) :
    √(mass n d) / 5 ≤ avg n (fun e => |form n d e|) := by
  let M := √(mass n d)
  have hm : 0 ≤ M := sqrt_nonneg _
  have he : M^2 = mass n d := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have h := avg_mono n (f := fun e => 9 * M^2 * form n d e ^ 2)
    (g := fun e => 27 * M^3 * |form n d e| + form n d e ^ 4)
    (fun e => polynomial (form n d e) M hm)
  rw [avg_mul,avg_add,avg_mul,second] at h
  have h₄ := fourth n d
  rw [← he] at h h₄
  rcases eq_or_lt_of_le hm with hm'|hm'
  · change M / 5 ≤ _
    rw [← hm',zero_div,← avg_const n 0]
    exact avg_mono n (fun _ => abs_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 27 * M^3 by positivity)
  change 27 * M^3 * (M / 5) ≤ _
  linarith [show 0 ≤ M^4 by positivity]

end

end BeyondBox.AdjacentWeights
