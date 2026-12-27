module

public import BeyondBox.SignedTest.Rect

/-!
# Growth of finite images of integer rectangles
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest.Plane


variable {G : Type} [AddCommGroup G] [Fintype G] {U V t r s : ℝ}
    {φ : (ℤ × ℤ) →+ G}

omit [Fintype G] in
theorem tiny_injective (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hker : ∀ p : ℤ × ℤ, φ p = 0 → |(p.1:ℝ)| < t * U → |(p.2:ℝ)| < t * V → p = 0) :
    Set.InjOn φ (box U V (t/3) : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have h := mem_box.mp (box_add hp (box_neg hq))
  rw [← sub_eq_add_neg] at h
  apply sub_eq_zero.mp
  exact hker (p-q) (by rw [map_sub,he,sub_self])
    (h.1.trans_lt (mul_lt_mul_of_pos_right (by linarith) hU))
    (h.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) hV))

private theorem exits (hs : Function.Surjective φ) (A : Finset G)
    (h0 : 0 ∈ A) (hA : A ≠ univ) (hu : 1 ≤ r*U) (hv : 1 ≤ r*V) :
    ∃ g ∈ A, ∃ p ∈ box U V r, g + φ p ∉ A := by
  by_contra! h
  have hl (g : G) (hg : g ∈ A) (p : ℤ × ℤ) (hp : p ∈ box U V r) (i : ℤ) :
      g + φ (i • p) ∈ A := by
    induction i using Int.induction_on with
    | zero => simpa
    | succ i ih => simpa only [add_zsmul,one_zsmul,map_add,add_assoc] using h _ ih p hp
    | pred i ih =>
      rw [sub_zsmul,one_zsmul,map_add,← add_assoc]
      exact h _ ih (-p) (box_neg hp)
  apply hA
  apply eq_univ_of_forall
  intro g
  obtain ⟨⟨x,y⟩,rfl⟩ := hs g
  have hx : ((1,0) : ℤ × ℤ) ∈ box U V r := by
    simp [hu,show 0 ≤ r*V by linarith]
  have hy : ((0,1) : ℤ × ℤ) ∈ box U V r := by
    simp [hv,show 0 ≤ r*U by linarith]
  have hh := hl _ (hl _ h0 _ hx x) _ hy y
  rw [zero_add,← map_add] at hh
  simpa [Prod.smul_mk,smul_eq_mul] using hh

private theorem grow (hs : Function.Surjective φ)
    (hU : 0 < U) (hV : 0 < V) (hs' : 0 ≤ s) (hu : 1 ≤ r*U)
    (hv : 1 ≤ r*V) (hr : 0 ≤ r) (htr : t/3 ≤ r)
    (hi : Set.InjOn φ (box U V (t/3) : Set (ℤ × ℤ)))
    (hn : (box U V (s+3*r)).image φ ≠ univ) :
    ((box U V s).image φ).card + (box U V (t/3)).card ≤
      ((box U V (s+3*r)).image φ).card := by
  have hmid : (box U V (s+r)).image φ ≠ univ := by
    intro he
    apply hn
    have hh := image_mono (f := φ) (box_mono hU.le hV.le (show s+r ≤ s+3*r by linarith))
    rw [he] at hh
    exact eq_univ_of_forall (fun _ => hh (mem_univ _))
  have h0 : 0 ∈ (box U V (s+r)).image φ :=
    mem_image.mpr ⟨0,zero_mem hU.le hV.le (by linarith),map_zero φ⟩
  obtain ⟨g,hg,p,hp,he⟩ := exits hs _ h0 hmid hu hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
  let f : ℤ × ℤ → G := fun z => φ q + φ p + φ z
  have hf : Set.InjOn f (box U V (t/3) : Set (ℤ × ℤ)) :=
    fun _ hx _ hy heq => hi hx hy (add_left_cancel heq)
  have hd : Disjoint ((box U V s).image φ) ((box U V (t/3)).image f) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hx
    apply he
    refine mem_image.mpr ⟨y + -z,box_add hy (box_neg (box_mono hU.le hV.le htr hz)),?_⟩
    rw [map_add,map_neg,hy']
    simp [f]
  rw [← card_image_of_injOn hf,← card_union_of_disjoint hd]
  apply card_le_card
  refine union_subset (image_mono φ (box_mono hU.le hV.le (by linarith))) ?_
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact mem_image.mpr ⟨q+p+z,box_mono hU.le hV.le (by linarith)
    (box_add (box_add hq hp) hz),by simp [f]⟩

private theorem iterate_grow (hs : Function.Surjective φ)
    (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hu : 1 ≤ r*U) (hv : 1 ≤ r*V) (hr : 0 < r) (htr : t/3 ≤ r)
    (hi : Set.InjOn φ (box U V (t/3) : Set (ℤ × ℤ)))
    (hvol : r*t*U*V ≤ 3*((box U V (t/3)).card : ℝ))
    (hs' : t/3 ≤ s) (hn : (box U V s).image φ ≠ univ) :
    s*t*U*V ≤ 12*(((box U V s).image φ).card : ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt (s / (3*r))
  replace h := (div_lt_iff₀ (show 0 < 3*r by positivity)).mp h
  induction n generalizing s with
  | zero => simp only [Nat.cast_zero,zero_mul] at h; linarith
  | succ n ih =>
    by_cases hsr : s < 4*r
    · have ha := card_le_card (image_mono (f := φ) (box_mono hU.le hV.le hs'))
      rw [card_image_of_injOn hi] at ha
      have hb : ((box U V (t/3)).card:ℝ) ≤ ((box U V s).image φ).card :=
        by exact_mod_cast ha
      have hc := mul_le_mul_of_nonneg_right hsr.le (show 0 ≤ t*U*V by positivity)
      linarith
    · replace hsr := le_of_not_gt hsr
      have hg := grow (s := s-3*r) hs hU hV (by linarith) hu hv hr.le htr hi (by simpa)
      rw [sub_add_cancel] at hg
      have hg' : (((box U V (s-3*r)).image φ).card : ℝ) + (box U V (t/3)).card ≤
          ((box U V s).image φ).card := by exact_mod_cast hg
      have hne : (box U V (s-3*r)).image φ ≠ univ := by
        intro he
        apply hn
        have hh := image_mono (f := φ) (box_mono hU.le hV.le (show s-3*r ≤ s by linarith))
        rw [he] at hh
        exact eq_univ_of_forall (fun _ => hh (mem_univ _))
      push_cast at h
      have hm := ih (s := s-3*r) (by linarith) hne (by linarith)
      linarith

theorem image_large (hs : Function.Surjective φ)
    (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hi : Set.InjOn φ (box U V (t/3) : Set (ℤ × ℤ)))
    (hs' : t/3 ≤ s) (hn : (box U V s).image φ ≠ univ) :
    s*t*U*V ≤ 12*(((box U V s).image φ).card : ℝ) := by
  let r := max (t/3) (max (1/U) (1/V))
  have hr : t/3 ≤ r := le_max_left _ _
  have h1 : 1/U ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : 1/V ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  refine iterate_grow hs hU hV ht ((div_le_iff₀ hU).mp h1) ((div_le_iff₀ hV).mp h2)
    (by linarith) hr hi ?_ hs' hn
  have hv := volume hU.le hV.le (show 0 ≤ t/3 by positivity)
  have h3 : t/3*U * (t/3*V) ≤ ((box U V (t/3)).card:ℝ) :=
    (mul_le_mul (le_max_right 1 (t/3*U)) (le_max_right 1 (t/3*V)) (by positivity) (by positivity)).trans hv
  have h4 : t/3*U * 1 ≤ ((box U V (t/3)).card:ℝ) :=
    (mul_le_mul (le_max_right 1 (t/3*U)) (le_max_left 1 (t/3*V)) (by positivity) (by positivity)).trans hv
  have h5 : 1 * (t/3*V) ≤ ((box U V (t/3)).card:ℝ) :=
    (mul_le_mul (le_max_left 1 (t/3*U)) (le_max_right 1 (t/3*V)) (by positivity) (by positivity)).trans hv
  unfold r
  rcases max_choice (t/3) (max (1/U) (1/V)) with h|h
  · rw [h]
    linarith
  rw [h]
  rcases max_choice (1/U) (1/V) with hu|hu
  · rw [hu,show 1/U*t*U*V = t*V by field_simp]
    linarith
  rw [hu,show 1/V*t*U*V = t*U by field_simp]
  linarith

end BeyondBox.SignedTest.Plane

namespace BeyondBox.SignedTest.Plane


variable {G : Type} [AddCommGroup G] {U V t : ℝ}
    (φ : (ℤ × ℤ) →+ G) (a b : ℝ)

theorem upper_translate :
    ((box U V t).image φ).card * ((rect a b U V).filter fun p => φ p = 0).card ≤
      (rect (a-t*U) (b-t*V) (U+2*t*U) (V+2*t*V)).card := by
  let S := (box U V t).image φ
  let T := rect (a-t*U) (b-t*V) (U+2*t*U) (V+2*t*V)
  let K := (rect a b U V).filter fun p => φ p = 0
  calc
    S.card * K.card = ∑ _g ∈ S, K.card := by simp
    _ ≤ ∑ g ∈ S, (T.filter fun p => φ p = g).card := by
      apply sum_le_sum
      intro g hg
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
      apply card_le_card_of_injOn (fun p => p + q)
      · intro p hp
        obtain ⟨hr,hz⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨rect_add hr hq, by simp [hz]⟩
      · exact fun _ _ _ _ he => add_right_cancel he
    _ = (T.filter fun p => φ p ∈ S).card := sum_card_fiberwise_eq_card_filter T S φ
    _ ≤ T.card := card_filter_le _ _

theorem lower_translate [Fintype G] (hs : (box U V t).image φ = univ) :
    (rect (a+t*U) (b+t*V) (U-2*t*U) (V-2*t*V)).card ≤
      Fintype.card G * ((rect a b U V).filter fun p => φ p = 0).card := by
  let T := rect (a+t*U) (b+t*V) (U-2*t*U) (V-2*t*V)
  let K := (rect a b U V).filter fun p => φ p = 0
  calc
    T.card = ∑ g : G, (T.filter fun p => φ p = g).card := by
      rw [sum_card_fiberwise_eq_card_filter T univ φ]
      simp
    _ ≤ ∑ _g : G, K.card := by
      apply sum_le_sum
      intro g _
      have hg : g ∈ (box U V t).image φ := by simp [hs]
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
      apply card_le_card_of_injOn (fun p => p + -q)
      · intro p hp
        obtain ⟨hr,hz⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨?_,by simp [hz]⟩
        unfold T at hr
        simpa only [add_sub_cancel_right,sub_add_cancel] using rect_add hr (box_neg hq)
      · exact fun _ _ _ _ he => add_right_cancel he
    _ = Fintype.card G * K.card := by simp

section


variable {H B U V t s C : ℝ}

theorem small_side (_hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (h : max 1 (t/3*U) * max 1 (t/3*V) ≤ B) :
    1 ≤ B ∧ t*U ≤ 3*B ∧ t*V ≤ 3*B ∧ t/3*t*U*V ≤ 3*B := by
  have h₁ := le_max_left (1:ℝ) (t/3*U)
  have h₂ := le_max_left (1:ℝ) (t/3*V)
  have h₃ := le_max_right (1:ℝ) (t/3*U)
  have h₄ := le_max_right (1:ℝ) (t/3*V)
  refine ⟨?_,?_,?_,?_⟩
  · linarith [(mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans h]
  · linarith [(mul_le_mul h₃ h₂ (by positivity) (by positivity)).trans h]
  · linarith [(mul_le_mul h₁ h₄ (by positivity) (by positivity)).trans h]
  · linarith [(mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans h]

theorem expand (hU : 0 < U) (hV : 0 < V) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h0 : 1 ≤ B) (hu : t*U ≤ 3*B)
    (hv : t*V ≤ 3*B) (he : s*t*U*V ≤ 24*B)
    (hc : B*C ≤ (U+2*s*U+1)*(V+2*s*V+1)) :
    t*C*B ≤ t*U*V + 220*B := by
  have hsu := mul_le_mul_of_nonneg_right hs' (show 0 ≤ t*U by positivity)
  have hsv := mul_le_mul_of_nonneg_right hs' (show 0 ≤ t*V by positivity)
  have hss := mul_le_mul_of_nonneg_right hs' (show 0 ≤ s*t*U*V by positivity)
  linarith [mul_le_mul_of_nonneg_left hc ht.le]

theorem contract (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hH : 0 < H) (hs : 0 ≤ s)
    (he : s*t*U*V ≤ 24*H) (hc : (1-3*s)*U*((1-3*s)*V) ≤ H*C) :
    t*(U*V/H-C) ≤ 150 := by
  have hp : 0 ≤ s*s*t*U*V := by positivity
  apply le_of_mul_le_mul_right _ hH
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hH.ne']
  linarith [mul_le_mul_of_nonneg_left hc ht.le]

end

end BeyondBox.SignedTest.Plane
