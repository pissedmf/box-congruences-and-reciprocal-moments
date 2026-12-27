module

public import BeyondBox.Pairs.PrimeBins
public import BeyondBox.BilliardTable.Bins

/-!
# Resampling a coordinate and bounding forbidden prime labels
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type} [∀ i, Fintype (κ i)]

def exchange (j : ι) : (∀ i, κ i) × κ j ≃ (∀ i, κ i) × κ j where
  toFun t := (Function.update t.1 j t.2, t.1 j)
  invFun t := (Function.update t.1 j t.2, t.1 j)
  left_inv t := by simp
  right_inv t := by simp

theorem resample (L : ∀ i, Law (κ i)) (j : ι) (f : (∀ i, κ i) → ℝ) :
    (Law.pi L).avg f = (Law.pi L).avg (fun w =>
      (L j).avg fun u => f (Function.update w j u)) := by
  let g (t : (∀ i, κ i) × κ j) :=
    (Law.pi L).w t.1 * (L j).w t.2 * f t.1
  let g' (t : (∀ i, κ i) × κ j) :=
    (Law.pi L).w t.1 * (L j).w t.2 * f (Function.update t.1 j t.2)
  have eq : ∑ t, g' t = ∑ t, g t := by
    apply Fintype.sum_equiv (exchange j)
    rintro ⟨w,u⟩
    change (∏ i, (L i).w (w i)) * (L j).w u * f (Function.update w j u) =
      (∏ i, (L i).w (Function.update w j u i)) * (L j).w (w j) * _
    rw [← mul_prod_erase _ _ (mem_univ j),
        ← mul_prod_erase univ (fun i => (L i).w (Function.update w j u i)) (mem_univ j)]
    have h : (∏ i ∈ univ.erase j, (L i).w (Function.update w j u i)) =
        ∏ i ∈ univ.erase j, (L i).w (w i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [h, Function.update_self]
    change _ = _ * _ * f (Function.update w j u)
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  calc
    _ = ∑ w, ∑ u, g (w,u) := by
      apply sum_congr rfl
      intro w _
      simp only [g, ← sum_mul, ← mul_sum, Law.total, mul_one]
    _ = ∑ w, ∑ u, g' (w,u) := eq.symm
    _ = _ := by simp only [Law.avg, g', mul_sum, mul_assoc]

variable (D : Buckets ι) (n : ι → ℕ)

abbrev Rows (D : Buckets ι) (n : ι → ℕ) := ∀ j, Fin (n j) → ↥(D.primes j)

def redraw (w : Rows D n) (j : ι) (k : Fin (n j)) (u : D.primes j) :
    Rows D n :=
  Function.update (β := fun i => Fin (n i) → ↥(D.primes i)) w j
    (Function.update (w j) k u)

theorem redraw_self (w : Rows D n) (j : ι) (k : Fin (n j)) (u : D.primes j) :
    D.picked n (redraw D n w j k u) ⟨j,k⟩ = u.val := by
  change (redraw D n w j k u j k).val = _
  simp [redraw]

theorem redraw_other (w : Rows D n) (j : ι) (k : Fin (n j)) (u : D.primes j)
    (t : Buckets.Slot n) (ht : t ≠ ⟨j,k⟩) :
    D.picked n (redraw D n w j k u) t = D.picked n w t := by
  rcases t with ⟨i,l⟩
  by_cases h : i = j
  · subst i
    have hl : l ≠ k := by intro he; subst l; exact ht rfl
    change (redraw D n w j k u j l).val = (w j l).val
    simp [redraw, hl]
  change (redraw D n w j k u i l).val = (w i l).val
  simp [redraw, h]

theorem single_draw (f : Rows D n → ℝ) (j : ι) (k : Fin (n j)) {B : ℝ}
    (h : ∀ w : Rows D n, (D.draw j).avg (fun u => f (redraw D n w j k u)) ≤ B) :
    (D.model n).law.avg f ≤ B := by
  let L (i : ι) := Law.pi (fun _ : Fin (n i) => D.draw i)
  change (Law.pi L).avg f ≤ B
  rw [resample L j]
  refine Law.bound _ fun w => ?_
  rw [show L j = Law.pi (fun _ : Fin (n j) => D.draw j) from rfl, resample _ k]
  refine Law.bound _ fun v => ?_
  specialize h (Function.update (β := fun i => Fin (n i) → ↥(D.primes i)) w j v)
  simpa only [redraw, Function.update_self, Function.update_idem] using h

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem draw_filter (D : Buckets ι) (j : ι) (P : ℕ → Prop) [DecidablePred P] :
    (D.draw j).avg (fun u => flag (P u.val)) =
      mass ((D.primes j).filter P) / mass (D.primes j) := by
  let f (p : ℕ) := (p:ℝ)⁻¹ / mass (D.primes j) * flag (P p)
  change (∑ p : D.primes j, f p.val) = _
  rw [← sum_subtype _ (fun p => Iff.rfl) f]
  unfold mass f flag
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun p _ => ?_
  split <;> simp [mass]

def Fine (D : Buckets ι) (n : ι → ℕ) (F : Finset ℕ) (w : D.Sample n) :=
  Function.Injective (D.picked n w) ∧ ∀ t, D.picked n w t ∉ F

def blocked (D : Buckets ι) (n : ι → ℕ) (F : Finset ℕ) (w : D.Sample n)
    (j : ι) (k : Fin (n j)) : Finset ℕ :=
  (D.primes j ∩ F) ∪ ((univ.erase k).image fun i => (w j i).val)

theorem blocked_same (D : Buckets ι) (n : ι → ℕ) (F : Finset ℕ) (w : D.Sample n)
    (j : ι) (k : Fin (n j)) (u : D.primes j) :
    blocked D n F (redraw D n w j k u) j k = blocked D n F w j k := by
  unfold blocked
  congr 1
  refine image_congr fun i hi => ?_
  change D.picked n (redraw D n w j k u) ⟨j,i⟩ = _
  exact redraw_other D n w j k u _ (by
    intro he
    exact (mem_erase.mp hi).1 (Fin.ext (congrArg (fun t : Buckets.Slot n => t.2.val) he)))

theorem fine_of_clear (D : Buckets ι) (n : ι → ℕ) (F : Finset ℕ) (w : D.Sample n)
    (h : ∀ j k, (w j k).val ∉ blocked D n F w j k) : Fine D n F w := by
  constructor
  · rintro ⟨j,k⟩ ⟨i,l⟩ he
    change (w j k).val = (w i l).val at he
    obtain rfl : j = i := D.separate j i _ (w j k).property
      (show (w j k).val ∈ D.primes i from he.symm ▸ (w i l).property)
    by_contra hn
    have hk : l ≠ k := by intro e; subst l; exact hn rfl
    exact h j k (mem_union_right _ (mem_image.mpr ⟨l, mem_erase.mpr ⟨hk, mem_univ _⟩, he.symm⟩))
  rintro ⟨j,k⟩ hp
  exact h j k (mem_union_left _ (mem_inter.mpr ⟨(w j k).property,hp⟩))

variable {m : ℕ} {T : ℝ}

def Sparse (D : Buckets (Fin m)) (F : Finset ℕ) :=
  ∀ j : Fin m, (D.primes j ∩ F).card ≤ j.val + 1

theorem single_block (mt : Mertens) (hT : Wide T) {n : Counts m} (hn : Above n)
    {F : Finset ℕ} (hF : Sparse (bins mt hT.large m) F) (j : Fin m) (k : Fin (n j)) :
    let D := bins mt hT.large m
    (D.model n).law.avg (fun w => flag ((w j k).val ∈ blocked D n F w j k)) ≤
      8 * (j.val + 1 : ℝ) / binScale T (j.val+1)^2 := by
  let D := bins mt hT.large m
  let u := binScale T (j.val+1)
  have hp : 0 < u := by have := binScale_big hT.large (j.val+1); unfold u; linarith
  refine single_draw D n _ j k (fun w => ?_)
  let H := blocked D n F w j k
  have heq (p : D.primes j) :
      flag ((redraw D n w j k p j k).val ∈ blocked D n F (redraw D n w j k p) j k) =
      flag (p.val ∈ H) := by
    change flag (D.picked n (redraw D n w j k p) ⟨j,k⟩ ∈ _) = _
    erw [blocked_same D n F w j k p, redraw_self D n w j k p]
  refine le_trans (Law.mono _ (fun p => (heq p).le)) ?_
  rw [draw_filter D j (fun p => p ∈ H)]
  have hc : (H.card : ℝ) ≤ 2 * ((j.val:ℝ)+1) := by
    have hi := card_union_le (D.primes j ∩ F) ((univ.erase k).image fun i => (w j i).val)
    have he : ((univ.erase k).image fun i => (w j i).val).card ≤ j.val + 1 :=
      card_image_le.trans ((card_le_card (erase_subset _ _)).trans
        (by simpa using hn.few j))
    have hF' : (D.primes j ∩ F).card ≤ j.val + 1 := hF j
    exact_mod_cast (show H.card ≤ 2 * (j.val+1) from hi.trans (by omega))
  let G := (D.primes j).filter fun p => p ∈ H
  have hG : G ⊆ H := fun _ he => (mem_filter.mp he).2
  have hm : mass G ≤ 2 * ((j.val:ℝ)+1) * (2/u^2) := by
    refine (sum_le_card_nsmul _ _ _ (fun p h => mass_atom hp (mem_filter.mp h).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hG)).trans hc) (by positivity)
  rw [div_le_iff₀ (D.pos j)]
  refine hm.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bin_half mt hT.large j) (by positivity))
  unfold u
  exact le_of_eq (by ring)

end BeyondBox.BilliardTable
