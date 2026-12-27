module

public import BeyondBox.CrossOutput.Primitive

/-!
# Injection of all surviving rows into the required twist range
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossOutput

variable {A B : ℤ} {P : ℕ} {s : Scale} {y : Entry} {i : DyadicIndex} {X : ℝ}

private theorem interval (hR : s.R^2 * (c A B * X) = s.H^3 * s.J)
    (h : Survives A B (K A B) P s y) :
    δ A B * X ≤ (make h).d ∧ ((make h).d:ℝ) ≤ X := by
  let e := ((make h).e:ℝ)
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hq : 0 ≤ (y.1.q:ℝ) := Nat.cast_nonneg _
  have hj : 0 ≤ (y.1.j:ℝ) := Nat.cast_nonneg _
  have hK := K_pos A B
  have hH := H_pos s
  have hJ := J_pos s
  have hr := R_pos s
  have hg : (G A B y.1 y.2:ℝ) = e * (y.1.q:ℝ)^2 := by
    have hnum : G A B y.1 y.2 = ((make h).e:ℤ) * (y.1.q:ℤ)^2 := (make h).numerator
    unfold e
    exact_mod_cast hnum
  have hb := G_bounds h.good h.test.toInBox
  rw [hg] at hb
  rw [Candidate.d,Nat.cast_mul]
  change δ A B * X ≤ y.1.j * e ∧ (y.1.j:ℝ) * e ≤ X
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 128*s.R^2 by positivity)
    calc
      _ = (K A B)^3 * (s.R^2 * (c A B * X)) := by unfold δ; ring
      _ = (s.J * ((K A B)^3 * s.H^3 / 2)) * 2 := by rw [hR]; ring
      _ ≤ (y.1.j * (e * (y.1.q:ℝ)^2)) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h.good.j hb.1 (by positivity) hj) (by norm_num)
      _ ≤ (y.1.j * (e * (8*s.R)^2)) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h.good.qlt.le _) he) hj) (by norm_num)
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    calc
      _ = y.1.j * (e * s.R^2) := by ring
      _ ≤ y.1.j * (e * (y.1.q:ℝ)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h.good.q _) he) hj
      _ ≤ (2*s.J) * (16 * (K A B)^3 * s.H^3) :=
        mul_le_mul h.good.jlt.le hb.2 (by positivity) (by positivity)
      _ = (32 * (K A B)^3) * (s.H^3 * s.J) := by ring
      _ = X * s.R^2 := by rw [← hR,c]; field_simp

theorem fits (hH : s.H = 2^i.1) (hJ : s.J = 2^i.2)
    (hR : s.R^2 * (c A B * X) = s.H^3 * s.J) (h : Survives A B (K A B) P s y) :
    (make h).Fits (δ A B) (K A B) X i := by
  obtain ⟨h₁,h₂⟩ := interval hR h
  refine ⟨h₁,h₂,?_,?_,?_,?_,?_⟩
  · rw [← hH]
    exact h.test.a
  · rw [← hH]
    exact h.test.alt
  · rw [← hH]
    refine (b_upper h.good h.test.toInBox).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [K_large A B]) (H_pos s).le
  · rw [← hJ,one_mul]
    exact h.good.j
  · rw [← hJ,one_mul]
    exact h.good.jlt

/-- A surviving row supplies the harmless value of the map outside the finite set. -/
theorem output (hH : s.H = 2^i.1) (hJ : s.J = 2^i.2)
    (hR : s.R^2 * (c A B * X) = s.H^3 * s.J) {S : Finset Entry} (hn : S.Nonempty)
    (hs : ∀ v ∈ S, Survives A B (K A B) P s v) :
    ∃ f : Entry → Candidate A B, (∀ v ∈ S, (f v).Fits (δ A B) (K A B) X i) ∧
      Set.InjOn f S := by
  obtain ⟨x,hx⟩ := hn
  let f (v : Entry) := if hv : v ∈ S then make (hs v hv) else make (hs x hx)
  have hf (v : Entry) (hv : v ∈ S) : f v = make (hs v hv) := by simp [f,hv]
  refine ⟨f,?_,?_⟩
  · intro v hv
    rw [hf v hv]
    exact fits hH hJ hR (hs v hv)
  intro v hv w hw he
  rw [hf v hv,hf w hw] at he
  exact recover (hs v hv) (hs w hw) he

end BeyondBox.CrossOutput
