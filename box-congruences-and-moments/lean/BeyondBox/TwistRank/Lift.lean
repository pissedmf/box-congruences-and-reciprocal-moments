module

public import BeyondBox.TwistRank.Rows
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

/-!
# Integer lifts of matrix units modulo a prime
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

variable {V : Type*} [AddCommGroup V] {p : ℕ}

def Reduced (S : AddSubgroup (V × V)) (a b c d : ZMod p) : Prop :=
  ∃ A B C D : ℤ, (A : ZMod p) = a ∧ (B : ZMod p) = b ∧ (C : ZMod p) = c ∧
    (D : ZMod p) = d ∧ ∀ x ∈ S, rows A B C D x ∈ S

namespace Reduced
variable {S : AddSubgroup (V × V)} {a b c d e f g h : ZMod p}

theorem one : Reduced S (1 : ZMod p) 0 0 1 := by
  refine ⟨1,0,0,1, by simp, by simp, by simp, by simp, ?_⟩
  intro x hx
  simpa [rows] using hx

theorem add (u : Reduced S a b c d) (v : Reduced S e f g h) :
    Reduced S (a+e) (b+f) (c+g) (d+h) := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,hu⟩ := u
  obtain ⟨E,F,G,H,rfl,rfl,rfl,rfl,hv⟩ := v
  refine ⟨A+E,B+F,C+G,D+H,by simp,by simp,by simp,by simp,?_⟩
  intro x hx
  have he : rows (A+E) (B+F) (C+G) (D+H) x =
      rows A B C D x + rows E F G H x := by
    apply Prod.ext <;> simp only [rows,Prod.fst_add,Prod.snd_add,add_smul] <;> abel
  rw [he]
  exact S.add_mem (hu x hx) (hv x hx)

theorem scale (u : Reduced S a b c d) (t : ZMod p) :
    Reduced S (t*a) (t*b) (t*c) (t*d) := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,hu⟩ := u
  let T := (t.cast : ℤ)
  have ht : (T : ZMod p) = t := ZMod.intCast_zmod_cast t
  refine ⟨T*A,T*B,T*C,T*D,by simp [ht],by simp [ht],by simp [ht],by simp [ht],?_⟩
  intro x hx
  have he : rows (T*A) (T*B) (T*C) (T*D) x = T • rows A B C D x := by
    simp only [rows,mul_smul,← smul_add]
    rfl
  rw [he]
  exact S.zsmul_mem (hu x hx) T

theorem mul (u : Reduced S a b c d) (v : Reduced S e f g h) :
    Reduced S (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,hu⟩ := u
  obtain ⟨E,F,G,H,rfl,rfl,rfl,rfl,hv⟩ := v
  refine ⟨A*E+B*G,A*F+B*H,C*E+D*G,C*F+D*H,by simp,by simp,by simp,by simp,?_⟩
  intro x hx
  have he : rows (A*E+B*G) (A*F+B*H) (C*E+D*G) (C*F+D*H) x =
      rows A B C D (rows E F G H x) := by
    apply Prod.ext <;> simp only [rows,add_smul,mul_smul,smul_add] <;> abel
  rw [he]
  exact hu _ (hv x hx)

theorem matrix_units [Fact p.Prime] (proj : Reduced S (1 : ZMod p) 0 0 0)
    (top : ∃ a b c d : ZMod p, Reduced S a b c d ∧ b ≠ 0)
    (bottom : ∃ a b c d : ZMod p, Reduced S a b c d ∧ c ≠ 0)
    (a b c d : ZMod p) : Reduced S a b c d := by
  have last : Reduced S (0 : ZMod p) 0 0 1 := by
    simpa using (Reduced.one.add (proj.scale (-1)))
  obtain ⟨_, v, _, _, h₁, hv⟩ := top
  obtain ⟨_, _, w, _, h₂, hw⟩ := bottom
  have e₁₂ : Reduced S (0 : ZMod p) 1 0 0 := by
    simpa [hv] using (((proj.mul h₁).mul last).scale v⁻¹)
  have e₂₁ : Reduced S (0 : ZMod p) 0 1 0 := by
    simpa [hw] using (((last.mul h₂).mul proj).scale w⁻¹)
  simpa using (((proj.scale a).add (e₁₂.scale b)).add ((e₂₁.scale c).add (last.scale d)))

theorem residual (M : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → ∀ a b c d : ZMod p, Reduced S a b c d) :
    FullResidue S M := by
  intro p hp hd a b c d
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hu⟩ := h p hp hd a b c d
  have aux (m n : ℤ) (he : (m : ZMod p) = n) : ∃ i : ℤ, m = n - i*p := by
    obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n p).mp he
    exact ⟨i, by rw [mul_comm, ← hi, sub_sub_cancel]⟩
  obtain ⟨i,rfl⟩ := aux _ _ hA
  obtain ⟨j,rfl⟩ := aux _ _ hB
  obtain ⟨k,rfl⟩ := aux _ _ hC
  obtain ⟨l,rfl⟩ := aux _ _ hD
  exact ⟨i,j,k,l,hu⟩

end Reduced
end BeyondBox.TwistRank
