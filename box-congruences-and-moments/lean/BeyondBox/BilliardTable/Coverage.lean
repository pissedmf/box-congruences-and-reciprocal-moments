module

public import BeyondBox.BilliardTable.Prefixes

/-!
# The reciprocal bound and the complete family of sieve prefixes
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m l : ℕ} {T C A : ℝ}

def width (C : ℝ) (u : ℕ) := C + (1 / 20 : ℝ) * u

theorem restricted_mass (b : Ballot A) (hC : 1 ≤ C) (s : Finset (Counts l))
    (hs : ∀ n ∈ s, Restricted m C n) :
    ∑ n ∈ s, weight n ≤ A * ((C+1) * (1 + (↑(m-l : ℕ) : ℝ)))^2 * decay l := by
  let u := m-l
  let B := (C+1)*(1+(u:ℝ))
  have hA := zero_le_one.trans b.large
  have hd := decay_pos l
  have hB : 0 < B := by
    have : 0 < C := by linarith
    unfold B
    positivity
  have hc : width C u + 1 ≤ B := by
    unfold width B
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  let H := range (⌊width C u⌋₊ + 1)
  have hm : ∀ n ∈ s, height n l ∈ H := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((hs _ hn).2 l le_rfl)))
  have hh : (H.card:ℝ) ≤ B := by
    have hu : 0 ≤ width C u := by unfold width; linarith [Nat.cast_nonneg (α := ℝ) u]
    rw [show H = range _ from rfl, card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hu]
  rw [← sum_fiberwise_of_maps_to hm]
  have hf (h : ℕ) (h' : h ∈ H) :
      ∑ n ∈ s with height n l = h, weight n ≤ A * B * decay l := by
    refine (b.forward _ (h := h) fun n hn =>
      ⟨(hs n (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩).trans ?_
    have hl : (h:ℝ)+1 ≤ B := by
      refine le_trans ?_ hh
      rw [show H = range _ from rfl, card_range]
      exact_mod_cast mem_range.mp h'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hA) hd.le
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  unfold B u
  ring

theorem growth_eq (m : ℕ) : growth m = 2 ^ (-c * m : ℝ) * (2:ℝ)^m := by
  have hp : 0 < log 2 := by positivity
  apply log_injOn_pos
  · exact Set.mem_Ioi.mpr (by unfold growth; positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  rw [growth, log_pow, log_mul (exp_pos _).ne' hp.ne', log_exp, log_mul (by positivity)
    (by positivity), log_rpow (by norm_num), log_pow, c]
  field_simp
  ring

def prefixConstant (T C A : ℝ) := exp 1 * (1 / log 2)^C * A * (C+1)^2 / T

theorem prefix_mass (mt : Mertens) (b : Ballot A) (hT : Wide T) (hC : 1 ≤ C)
    (S : Finset ℕ) (hs : ∀ a ∈ S, Squarefree a ∧ (bins mt hT.large l).supported a ∧
      Restricted m C ((bins mt hT.large l).counts a)) :
    mass S / binScale T l ≤ prefixConstant T C A * prefixBound m l := by
  let D := bins mt hT.large l
  let s := S.image D.counts
  let B := (1 / log 2 : ℝ)
  let u := m-l
  have ht : 0 < T := by linarith [hT.large]
  have hlog : 0 < log 2 := by positivity
  have hb : 1 ≤ B := by
    unfold B
    rw [le_div_iff₀ hlog]
    linarith [log_two_lt_d9]
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have ht' : ∀ n ∈ s, Restricted m C n := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact (hs a ha).2.2
  have hm : ∀ a ∈ S, D.counts a ∈ s := fun _ ha => mem_image_of_mem _ ha
  let M := exp 1 * growth l * B^(width C u)
  have hM : 0 ≤ M := by unfold M growth; positivity
  have he : mass S ≤ M * ∑ n ∈ s, weight n := by
    rw [mass, ← sum_fiberwise_of_maps_to hm, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hr : ∀ a ∈ S.filter (fun a => D.counts a = n), D.represented n a := by
      intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      rw [← h]
      exact D.ordered (hs a ha).2.1 (hs a ha).1
    refine (reciprocal_upper D n hr).trans ((massFactor_bounds n mt hT (ht' _ hn).1).2.trans ?_)
    have hl : B^height n l ≤ B^width C u := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hb ((ht' n hn).2 l le_rfl)
    have hg : 0 < growth l := by unfold growth; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by positivity)) (weight_pos n).le
  have hx := he.trans (mul_le_mul_of_nonneg_left (restricted_mass b hC s ht') hM)
  apply (div_le_iff₀ (binScale_pos ht l)).mpr
  refine hx.trans_eq ?_
  unfold M width
  rw [rpow_add hb', growth_eq]
  unfold prefixConstant prefixBound decay binScale B u
  field_simp

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {i m l : ℕ} {T C A : ℝ}

theorem rough_mono {z z' : ℝ} {n : ℕ} (hz : z ≤ z') (h : Rough z' n) : Rough z n :=
  fun p hp hd => hz.trans_lt (h p hp hd)

theorem part_dvd (T : ℝ) (l : ℕ) {a : ℕ} (ha : Squarefree a) : part T l a ∣ a :=
  ⟨rest T l a,(part_mul T l ha).symm⟩

theorem part_pos (T : ℝ) (l : ℕ) {a : ℕ} (ha : Squarefree a) : 0 < part T l a :=
  Nat.pos_of_dvd_of_pos (part_dvd T l ha) (Nat.pos_of_ne_zero ha.ne_zero)

theorem part_cover (hT : Wide T) (hl : l ≤ m) {a p q : ℕ} (ha : Squarefree a)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hlp : exp (binScale T (m+1)) < p)
    (hlq : exp (binScale T (m+1)) < q) :
    part T l a ∣ a * (p*q) ∧ Rough (exp (binScale T l)) (a * (p*q) / part T l a) := by
  have ht : 0 < T := by linarith [hT.large]
  have he : a * (p*q) = part T l a * (rest T l a * (p*q)) := by
    rw [← mul_assoc (part T l a) (rest T l a) (p*q), part_mul T l ha]
  rw [he, Nat.mul_div_cancel_left _ (part_pos T l ha)]
  refine ⟨dvd_mul_right _ _, rough_mul (rest_rough ht _ _) ?_⟩
  exact rough_mono (exp_le_exp.mpr (binScale_mono ht.le (Nat.le_succ_of_le hl)))
    (rough_mul (rough_prime hp hlp) (rough_prime hq hlq))

theorem supply (mt : Mertens) (b : Ballot A) (hT : Wide T) (hC : 1 ≤ C)
    {S : Finset ℕ} {D : ℕ → Finset ℕ} (hne : S.Nonempty)
    (hs : ∀ a ∈ S, Class (bins mt hT.large m) C a)
    (hd : ∀ a ∈ S, Selection a (D a))
    (hsmall : ∀ a ∈ S, Small i (exp (binScale T (m+1))) a)
    (hscale : Scale i (exp (binScale T (m+1)))) :
    Nonempty (PrefixData (blocks i S D) m T (heightConstant C) (prefixConstant T C A)) := by
  let P (l : ℕ) := S.image (part T l)
  refine ⟨⟨P, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨a,ha⟩ := hne
    exact mem_image.mpr ⟨a,ha,part_zero mt hT (hs _ ha).2.1⟩
  · intro l _ a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact part_pos T l (hs _ hx).1
  · intro l hl a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have h := hs x hx
    exact prefix_height mt hT hC hl (h.1.squarefree_of_dvd (part_dvd T l h.1))
      (part_support mt hT h.2.1 l) (restricted_part mt hT hl h)
  · intro l hl
    simp only [one_div]
    refine prefix_mass mt b hT hC (P l) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have h := hs x hx
    exact ⟨h.1.squarefree_of_dvd (part_dvd T l h.1), part_support mt hT h.2.1 l,
      restricted_part mt hT hl h⟩
  intro l hl n hn
  obtain ⟨a,ha,hn⟩ := mem_biUnion.mp hn
  obtain ⟨_,p,q,he,hp,hq,hlp,hlq,_⟩ := pieces_spec (hsmall _ ha) hscale (hd _ ha) hn
  rw [he]
  exact ⟨_,mem_image_of_mem (part T l) ha,part_cover hT hl (hs a ha).1 hp hq hlp hlq⟩

end BeyondBox.BilliardTable
