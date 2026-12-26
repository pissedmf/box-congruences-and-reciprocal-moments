module

public import BeyondBox.Size.Action
public import BeyondBox.Osculation.Determinant

/-!
# The sum of two directional weights in the contact determinant
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

variable {D : Scale K} {δ α β : ℝ} {x y : K[X]} {z : K}

def Ramp (D : Scale K) (r α : ℝ) (x : K[X]) :=
  ∀ i : ℕ, D.high (x.coeff i) (i*r-α)

theorem Ramp.mul (hx : Ramp D t α x) (hy : Ramp D t β y) :
    Ramp D t (α+β) (x*y) := by
  intro i
  rw [coeff_mul]
  apply D.sum
  rintro ⟨a,b⟩ hab
  obtain rfl : a+b=i := mem_antidiagonal.mp hab
  simp only [Nat.cast_add]
  exact D.lower (D.mul (hx a) (hy b)) (by linarith)

theorem Ramp.sub (hx : Ramp D t α x) (hy : Ramp D t α y) :
    Ramp D t α (x-y) := by
  intro i
  rw [coeff_sub]
  exact D.sub (hx _) (hy _)

theorem Ramp.apply {n : ℕ} (ht : 0 ≤ t) (hx : Ramp D t α x) (hd : X^n ∣ x)
    (hz : D.high z 0) : D.high (x.eval z) (n*t-α) := by
  rw [eval_eq_sum]
  unfold Polynomial.sum
  apply D.sum
  intro i _
  dsimp only
  by_cases hi : i < n
  · rw [X_pow_dvd_iff.mp hd i hi,zero_mul]
    exact D.zero _
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (not_lt.mp hi) : (n:ℝ) ≤ i) ht
  exact D.lower (D.mul (hx i) (D.pow i hz)) (by linarith)

/-- One finite level after differentiating the two contact equations.
The two columns are (x,y) and (p,q). The gradient is (A,B). -/
def Site (D : Scale K) (z X₁ Y₁ X₂ Y₂ : K) (δ : ℝ) : Prop :=
  ∃ (x y p q A B : K[X]) (n e : ℕ) (r α β : ℝ),
    x.eval z = X₁ ∧ y.eval z = Y₁ ∧ p.eval z = X₂ ∧ q.eval z = Y₂ ∧
    (¬ X^(e+1) ∣ A ∨ ¬ X^(e+1) ∣ B) ∧
    X^(n+e) ∣ A*x+B*y ∧ X^(n+e) ∣ A*p+B*q ∧
    Ramp D r α x ∧ Ramp D r β y ∧ Ramp D r α p ∧ Ramp D r β q ∧
    0 ≤ r ∧ δ ≤ n*r-(α+β)

theorem Site.high {X₁ Y₁ X₂ Y₂ : K} (h : Site D z X₁ Y₁ X₂ Y₂ δ)
    (hz : D.high z 0) : D.high (X₁*Y₂-X₂*Y₁) δ := by
  obtain ⟨x,y,p,q,A,B,n,e,r,a,b,rfl,rfl,rfl,rfl,hG,h₁,h₂,hx,hy,hp,hq,hr,hd⟩ := h
  have he := Osculation.eliminate _ _ _ _ _ _ hG h₁ h₂
  rw [mul_comm y p] at he
  have hf := D.lower (((hx.mul hq).sub (hp.mul hy)).apply hr he hz) hd
  rwa [eval_sub,eval_mul,eval_mul] at hf

end BeyondBox.Size
