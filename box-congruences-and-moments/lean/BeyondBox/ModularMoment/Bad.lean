module

public import BeyondBox.ModularMoment.Good
public import BeyondBox.Drift.Spacing

/-!
# Divisor bounds for a single residue, including zero
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {R N X Y : ℝ} {q H : ℕ} {a c : ℤ}

def product (v : ℕ × ℕ) := v.1*v.2

theorem product_mem {z : ℕ} (hz : z ∈ (Hyperbola.box a c q 0 X 0 Y).image product)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 < z ∧ (z:ℝ) ≤ X*Y ∧ (q:ℤ) ∣ a*z-c := by
  obtain ⟨⟨i,j⟩,hv,rfl⟩ := mem_image.mp hz
  simp only [Hyperbola.box,domain,strip,mem_filter,mem_product,mem_Ioc,Nat.floor_zero] at hv
  obtain ⟨⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩,hc⟩ := hv
  refine ⟨Nat.mul_pos hi hj,?_,?_⟩
  · rw [product,Nat.cast_mul]
    exact mul_le_mul ((Nat.le_floor_iff hx).mp hi') ((Nat.le_floor_iff hy).mp hj')
      (Nat.cast_nonneg _) hx
  · rw [product,Nat.cast_mul,← mul_assoc]
    exact hc

theorem product_count (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (c : ℤ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (((Hyperbola.box a c q 0 X 0 Y).image product).card:ℝ) ≤ 1 + (X*Y)/q := by
  apply Drift.line hq (mul_nonneg hx hy)
  · intro v hv w hw
    apply ha.symm.dvd_of_dvd_mul_left
    have h := dvd_sub (product_mem hw hx hy).2.2 (product_mem hv hx hy).2.2
    rwa [sub_sub_sub_cancel_right,← mul_sub] at h
  · intro v _ w hw
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (product_mem hw hx hy).2.1

theorem product_fibre {z : ℕ} (hz : 0 < z) (T : Finset (ℕ × ℕ)) :
    (T.filter fun v => product v = z).card ≤ z.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨i,j⟩ hp
    exact Nat.mem_divisors.mpr ⟨⟨j,(mem_filter.mp hp).2.symm⟩,hz.ne'⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hp' he
    change i = k at he
    subst k
    have h : i*j = z := (mem_filter.mp hp).2
    have h' : i*l = z := (mem_filter.mp hp').2
    have hi : 0 < i := Nat.pos_of_ne_zero (fun h₀ => by rw [h₀,zero_mul] at h; exact hz.ne' h.symm)
    exact Prod.ext rfl (Nat.mul_left_cancel hi (h.trans h'.symm))

theorem Supply.observed (s : Supply R N q H) (ha : IsCoprime a (q:ℤ))
    (c : ℤ) (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    Hyperbola.count a c q 0 X 0 Y ≤ (1 + X*Y/q) * R := by
  let T := Hyperbola.box a c q 0 X 0 Y
  let V := T.image product
  have hr := zero_lt_one.trans_le s.large
  have hn := zero_lt_one.trans_le s.site
  have hf (z : ℕ) (hz : z ∈ V) : ((T.filter fun v => product v = z).card:ℝ) ≤ R := by
    obtain ⟨h₁,h₂,_⟩ := product_mem hz hx hy
    refine (Nat.cast_le.mpr (product_fibre h₁ T)).trans (s.tau _ h₁ ?_)
    rw [← mul_pow,sq]
    exact h₂.trans (mul_le_mul hX hY hy (by positivity))
  have he : (∑ z ∈ V, ((T.filter fun v => product v = z).card:ℝ)) = (T.card:ℝ) := by
    have h : ∀ v ∈ T, product v ∈ V := fun v hv => mem_image_of_mem product hv
    simpa using sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))
  change (T.card:ℝ) ≤ _
  rw [← he]
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (product_count s.pos ha c hx hy) hr.le

/-- The crude estimate also controls the complete-Hyperbola.box model. -/
theorem Supply.bad (s : Supply R N q H) (ha : IsCoprime a (q:ℤ))
    (c : ℤ) (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    |Hyperbola.count a c q 0 X 0 Y - expected q c X Y| ≤
      2*R^3*N^2/q := by
  have hp := s.pos
  have hr := zero_lt_one.trans_le s.large
  have hn := zero_lt_one.trans_le s.site
  have hv : (q:ℝ) ≤ R^2*N^2 := s.upper.trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ s.large))
  have hw : X*Y ≤ R^2*N^2 := by
    rw [← mul_pow,sq]
    exact mul_le_mul hX hY hy (by positivity)
  have hg : G q c ≤ R :=
    (G_le s.pos c).trans ((Endpoint.gle _).trans (s.divisors (dvd_refl _)))
  have hu := mul_le_mul (div_le_div_of_nonneg_right hw (Nat.cast_nonneg q))
    hg (G_nn _ _) (by positivity)
  have ht : expected q c X Y ≤ 2*R^3*N^2/q := by
    refine hu.trans ?_
    field_simp
    norm_num
  have he : 0 ≤ expected q c X Y := mul_nonneg (by positivity) (G_nn _ _)
  have ho : Hyperbola.count a c q 0 X 0 Y ≤ 2*R^3*N^2/q := by
    refine (s.observed ha c hx hX hy hY).trans ?_
    field_simp
    linarith only [hv,hw]
  have hx' : 0 ≤ Hyperbola.count a c q 0 X 0 Y := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

end BeyondBox.ModularMoment.Pair
