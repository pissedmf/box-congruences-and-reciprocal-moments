module

public import BeyondBox.SphereCaps.Contract

/-!
# The improvement for a residue class, including the common content
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereCaps

def classCenter (m : ℕ) (a : Vec ℤ) : Vec ℝ := fun i => -(a i : ℝ) / m

theorem class_den {m : ℕ} (hm : 0 < m) (a : Vec ℤ) :
    den (classCenter m a) * common m a = m := by
  have he : content (-a) = content a := by simp [content]
  have h := den_mul_common (c := classCenter m a) (w := -a) hm (fun i => by
    simp only [classCenter,Pi.neg_apply,Int.cast_neg]
    rw [mul_div_cancel₀ _ (by positivity)])
  simpa only [common,he] using h

def translated (m : ℕ) (a x : Vec ℤ) : Vec ℤ := fun i => (x i - a i) / m

theorem translated_eq {m : ℕ} {a x : Vec ℤ} (h : ∀ i, (m : ℤ) ∣ x i - a i) (i : Fin 3) :
    (m : ℤ) * translated m a x i = x i - a i := (mul_comm _ _).trans (Int.ediv_mul_cancel (h i))

theorem translated_cast {m : ℕ} {a x : Vec ℤ} (hm : 0 < m)
    (h : ∀ i, (m : ℤ) ∣ x i - a i) (i : Fin 3) :
    (translated m a x i : ℝ) = ((x i : ℝ) - a i) / m := by
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast translated_eq h i

theorem residue {Q : Form} (hc : CubeBound Q) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (m : ℕ) (a : Vec ℤ) (R : ℝ) (z : Vec ℝ) (r : ℝ) (S : Finset (Vec ℤ)),
        0 < m → 0 < R → 0 ≤ r →
        (∀ x ∈ S, Q.q (fun i => (x i : ℝ)) = R^2 ∧ Ball z r x ∧
          ∀ i, (m : ℤ) ∣ x i - a i) →
        (S.card : ℝ) ≤ A * (1+r/m)^ε * (1+common m a*r^2/((m : ℝ)^2*R)) := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := hc ε hε
  refine ⟨A,hA,?_⟩
  intro m a R z r S hm hR hr hs
  let c := classCenter m a
  let u := common m a
  let z' : Vec ℝ := fun i => (z i - a i) / m
  have hi : Set.InjOn (translated m a) S := by
    intro x hx y hy he
    funext i
    exact sub_left_inj.mp ((translated_eq (hs _ hx).2.2 i).symm.trans
      (by rw [he,translated_eq (hs _ hy).2.2]))
  have hsites : Sites Q c (R/m) z' (r/m) (S.image (translated m a)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨he,hb,hx⟩ := hs x hx
    constructor
    · have ht : offset c (translated m a x) = fun i => (m : ℝ)⁻¹ * (x i : ℝ) := by
        funext i
        simp only [offset,c,classCenter,translated_cast hm hx]
        ring
      rw [ht,Q.q_scale,he,div_eq_mul_inv,mul_pow,mul_comm]
    intro i
    rw [translated_cast hm hx]
    change |((x i : ℝ)-a i)/m - (z i-a i)/m| ≤ _
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hb.coordinate hr i) (by positivity)
  have hh := h c (R/m) z' (r/m) _ (by positivity) (by positivity) hsites
  rw [card_image_of_injOn hi] at hh
  have hd : (den c : ℝ) * (u : ℝ) = m := by exact_mod_cast class_den hm a
  have hu : 0 < u := common_pos hm a
  have hd' : (den c : ℝ) ≠ 0 := left_ne_zero_of_mul (hd.trans_ne (by positivity))
  have hf : (r/m)^2 / (den c*(R/m)) = u*r^2/((m : ℝ)^2*R) := by
    field_simp
    nlinarith [congrArg (fun v : ℝ => v * r^2) hd]
  simpa only [estimate,hf,mul_assoc] using hh

end BeyondBox.SphereCaps
