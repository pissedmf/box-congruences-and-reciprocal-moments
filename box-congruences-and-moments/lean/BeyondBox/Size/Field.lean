module

public import BeyondBox.Size.Sequence

/-!
# The limit field and its characteristic
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

namespace Stream

variable (U : Stream ι)

theorem lift_inv (x : U.Ring) (hx : x ∉ U.null) :
    ∃ y : U.Ring, 1-x*y ∈ U.null := by
  let z (i) := (U.read i x)⁻¹
  have hm : z ∈ U.moderate := by
    intro t ht
    filter_upwards [U.unit x hx (-t) (by linarith)] with i hi
    obtain ⟨a,ha,he⟩ := (U.D i).dual hi
    exact (U.D i).lower he (by linarith)
  refine ⟨⟨z,hm⟩,1,one_pos,?_⟩
  filter_upwards [U.unit x hx 1 one_pos] with i hi
  have hn : U.read i x ≠ 0 := fun hz => hi (by rw [hz];exact (U.D i).zero _)
  rw [map_sub,map_one,map_mul,show U.read i ⟨z,hm⟩ = (U.read i x)⁻¹ by rfl,
    mul_inv_cancel₀ hn,sub_self]
  exact (U.D i).zero _

instance maximal : U.null.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨i,hi⟩ := h.exists
    rw [map_one] at hi
    exact ht.not_ge (Scale.order_le one_ne_zero hi (by rw [inv_one,neg_zero]; exact (U.D i).one))
  intro J x hj hx h
  obtain ⟨y,hy⟩ := U.lift_inv x hx
  simpa using J.add_mem (hj hy) (J.mul_mem_right y h)

def Limit := U.Ring ⧸ U.null

instance limitField : Field U.Limit := Ideal.Quotient.field _

def take : U.Ring →+* U.Limit := Ideal.Quotient.mk U.null

theorem lift (x : U.Limit) : ∃ a, U.take a = x := Ideal.Quotient.mk_surjective x

theorem eq (x y : U.Ring) :
    U.take x = U.take y ↔ ∃ t : ℝ, 0 < t ∧
      ∀ᶠ i in U.l, (U.D i).high (U.read i x - U.read i y) t := by
  change Ideal.Quotient.mk U.null x = Ideal.Quotient.mk U.null y ↔ _
  rw [Ideal.Quotient.eq]
  change (∃ t : ℝ, 0 < t ∧ ∀ᶠ i in U.l, (U.D i).high (U.read i (x-y)) t) ↔ _
  simp only [map_sub]

def Growing := ∀ n : ℕ, 0 < n → ∀ᶠ i in U.l, (n:(U.D i).Res) ≠ 0

theorem char_zero (h : U.Growing) : CharZero U.Limit := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra ht
  have hh : U.take n = 0 := (map_natCast _ n).trans hn
  obtain ⟨t,ht',h'⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hh
  obtain ⟨i,hi,h₀⟩ := (h'.and (h n (Nat.pos_of_ne_zero ht))).exists
  apply h₀
  rw [← map_natCast (U.D i).red n]
  apply (U.D i).vanishes _ t ht'
  rw [map_natCast] at hi
  simpa using hi

end Stream

end BeyondBox.Size
