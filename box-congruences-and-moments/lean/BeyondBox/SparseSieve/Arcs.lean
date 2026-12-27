module

public import BeyondBox.MultiplierMoment.Removal
public import BeyondBox.SignedTest.Rect

/-!
# Comparison at an unchanged endpoint through a boundary of integer residues
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open MultiplierMoment

/-- A half-open arc avoiding the zero endpoint. -/
def hit (α θ : ℝ) (w : ℕ) : Prop :=
  ∃ k : ℤ, 0 < α*w - k ∧ α*w - k ≤ θ

def near (c E : ℝ) : Finset ℤ := Ioc ⌊c-E-1⌋ ⌊c-E-1+(2*E+1)⌋

def edges (B E : ℝ) := near 0 E ∪ near B E

theorem near_mem {r : ℤ} {c E : ℝ} (hl : c-E ≤ r) (hu : (r:ℝ) ≤ c+E) :
    r ∈ near c E := by
  rw [near,mem_Ioc,Int.floor_lt,Int.le_floor]
  constructor <;> linarith

theorem edges_bound (B : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    ((edges B E).card : ℝ) ≤ 4*E+4 := by
  have h (x : ℝ) : ((near x E).card:ℝ) ≤ 2*E+1+1 :=
    (SignedTest.Plane.side (x-E-1) (show 0 ≤ 2*E+1 by positivity)).2
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  linarith [h 0,h B]

def matched (q : ℕ) (a : ℤ) (L : Finset ℤ) (w : ℕ) : Prop :=
  ∃ r ∈ L, a*w ≡ r [ZMOD q]

variable {α θ E : ℝ} {a : ℤ} {w q : ℕ}

private theorem as_initial {B : ℝ} {r : ℤ} (hl : 0 < (r:ℝ)) (hu : (r:ℝ) ≤ B) :
    r ∈ initial ⌊B⌋₊ := by
  have hp : 0 < r := by exact_mod_cast hl
  have he : ((r.toNat:ℕ):ℝ) = r := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
  have h := Nat.le_floor (he.trans_le hu)
  rw [mem_initial]
  omega

/-- With no integer close to either endpoint, both arc predicates agree.
The lower and upper endpoint conventions are retained exactly. -/
theorem arc_agreement (hq : 0 < q) (ht : 0 ≤ θ)
    (hc : |α*w*q - (a:ℝ)*w| ≤ E)
    (hn : ¬matched q a (edges (θ*q) E) w) :
    hit α θ w ↔ matched q a (initial ⌊θ*q⌋₊) w := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ha := abs_le.mp hc
  constructor
  · rintro ⟨k,h₁,h₂⟩
    let r := a*w-k*(q:ℤ)
    have hm : a*w ≡ r [ZMOD q] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-k,by unfold r; ring⟩
    have he : (r:ℝ) = (a:ℝ)*w-(k:ℝ)*q := by unfold r; push_cast; rfl
    have hl : -E ≤ (r:ℝ) := by linarith [mul_pos h₁ hq']
    have hu : (r:ℝ) ≤ θ*q+E := by linarith [mul_le_mul_of_nonneg_right h₂ hq'.le]
    refine ⟨r,as_initial ?_ ?_,hm⟩
    · by_contra! h
      exact hn ⟨r,mem_union_left _ (near_mem (by linarith)
        (by linarith [(abs_nonneg _).trans hc])),hm⟩
    · by_contra! h
      exact hn ⟨r,mem_union_right _ (near_mem (by linarith [(abs_nonneg _).trans hc]) hu),hm⟩
  · rintro ⟨r,hr,hm⟩
    obtain ⟨hl,hu⟩ := mem_initial.mp hr
    have hl' : (1:ℝ) ≤ r := by exact_mod_cast hl
    have hu' : (r:ℝ) ≤ θ*q := (show (r:ℝ) ≤ ⌊θ*q⌋₊ by exact_mod_cast hu).trans
      (Nat.floor_le (by positivity))
    have h₁ : E < (r:ℝ) := by
      by_contra! h
      exact hn ⟨r,mem_union_left _ (near_mem
        (by linarith [(abs_nonneg _).trans hc]) (by linarith)),hm⟩
    have h₂ : (r:ℝ) < θ*q-E := by
      by_contra! h
      exact hn ⟨r,mem_union_right _ (near_mem h (by linarith [(abs_nonneg _).trans hc])),hm⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hm.symm
    have he : (a:ℝ)*w - r = q*(k:ℝ) := by exact_mod_cast hk
    refine ⟨k,lt_of_mul_lt_mul_right ?_ hq'.le,
      le_of_mul_le_mul_right ?_ hq'⟩ <;> linarith

def rectangle (P : ℕ → Prop) (M N : ℕ) :=
  (Icc 1 M ×ˢ Icc 1 N).filter fun x => P (x.1*x.2)

theorem mem_rectangle {P : ℕ → Prop} {M N : ℕ} {u v : ℕ} :
    (u,v) ∈ rectangle P M N ↔ 1 ≤ u ∧ u ≤ M ∧ 1 ≤ v ∧ v ≤ N ∧ P (u*v) := by
  simp [rectangle,and_assoc]

theorem matched_le (q : ℕ) (a : ℤ) (L : Finset ℤ) (M N : ℕ) :
    (rectangle (matched q a L) M N).card ≤ F q a (initial M) (initial N) L := by
  let s := rectangle (matched q a L) M N
  have hex (x) (hx : x ∈ s) : ∃ r ∈ L, a*(x.1*x.2:ℕ) ≡ r [ZMOD q] :=
    (mem_filter.mp hx).2
  choose! r hr hm using hex
  unfold F
  refine card_le_card_of_injOn (fun x => ((x.1:ℤ),(x.2:ℤ),r x)) ?_ ?_
  · rintro ⟨u,v⟩ hx
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := mem_rectangle.mp hx
    have he := hm (u,v) hx
    simp only [Nat.cast_mul,← mul_assoc] at he
    change ((u:ℤ),(v:ℤ),r (u,v)) ∈ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_initial.mpr ⟨by omega,by omega⟩,
      mem_product.mpr ⟨mem_initial.mpr ⟨by change 1 ≤ (v:ℤ); omega,by change (v:ℤ) ≤ N; omega⟩,hr _ hx⟩⟩,he⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq,Int.natCast_inj] at h
    exact Prod.ext h.1 h.2.1

theorem initial_match {K : ℕ} (hq : K < q) (a : ℤ) (M N : ℕ) :
    F q a (initial M) (initial N) (initial K) =
      (rectangle (matched q a (initial K)) M N).card := by
  refine le_antisymm ?_ (matched_le q a _ M N)
  unfold F
  refine card_le_card_of_injOn (fun t : Triple => (t.1.toNat,t.2.1.toNat)) ?_ ?_
  · rintro ⟨u,v,r⟩ h
    simp only [mem_coe,mem_filter,mem_product,mem_initial] at h
    change (u.toNat,v.toNat) ∈ rectangle _ _ _
    rw [mem_rectangle]
    refine ⟨by omega,by omega,by omega,by omega,r,mem_initial.mpr h.1.2.2,?_⟩
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ u),
      Int.toNat_of_nonneg (by omega : 0 ≤ v),← mul_assoc]
    exact h.2
  · rintro ⟨u,v,r⟩ hx ⟨u',v',r'⟩ hy he
    simp only [mem_coe,mem_filter,mem_product,mem_initial] at hx hy
    simp only [Prod.mk.injEq] at he
    obtain rfl : u = u' := by omega
    obtain rfl : v = v' := by omega
    have hd := Int.modEq_iff_dvd.mp (hx.2.symm.trans hy.2)
    change (q:ℤ) ∣ r'-r at hd
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact Prod.ext rfl (Prod.ext rfl (show r = r' by omega))

private theorem compare_boxes (M N : ℕ) {P Q R : ℕ → Prop}
    (h : ∀ u : ℕ, 1 ≤ u → u ≤ M → ∀ v : ℕ, 1 ≤ v → v ≤ N →
      ¬ R (u*v) → (P (u*v) ↔ Q (u*v))) :
    |((rectangle P M N).card:ℝ) - (rectangle Q M N).card| ≤ (rectangle R M N).card := by
  have aux (P Q : ℕ → Prop) (hi : ∀ u : ℕ, 1 ≤ u → u ≤ M → ∀ v : ℕ, 1 ≤ v → v ≤ N →
      ¬ R (u*v) → P (u*v) → Q (u*v)) :
      ((rectangle P M N).card:ℝ) ≤ (rectangle Q M N).card + (rectangle R M N).card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le _ _))
    rintro ⟨u,v⟩ hp
    simp only [mem_union,mem_rectangle] at hp ⊢
    obtain ⟨h₁,h₂,h₃,h₄,hp⟩ := hp
    by_cases hr : R (u*v)
    · exact Or.inr ⟨h₁,h₂,h₃,h₄,hr⟩
    · exact Or.inl ⟨h₁,h₂,h₃,h₄,hi u h₁ h₂ v h₃ h₄ hr hp⟩
  have h₁ := aux P Q (fun u h₁ h₂ v h₃ h₄ hr => (h u h₁ h₂ v h₃ h₄ hr).mp)
  have h₂ := aux Q P (fun u h₁ h₂ v h₃ h₄ hr => (h u h₁ h₂ v h₃ h₄ hr).mpr)
  rw [abs_le]
  constructor <;> linarith

theorem unchanged_cutoff {M N : ℕ} {T : ℝ}
    (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) (ht : 0 ≤ θ) (hu : θ < 1)
    (hE : 0 ≤ E) (hT : Cost (M*N) T)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ M → ∀ v : ℕ, 1 ≤ v → v ≤ N →
      |α*(u*v:ℕ)*q - (a:ℝ)*(u*v:ℕ)| ≤ E) :
    |((rectangle (hit α θ) M N).card:ℝ) -
      F q a (initial M) (initial N) (initial ⌊θ*q⌋₊)| ≤
        T * ((M:ℝ)*N/q+1) * (4*E+4) := by
  have hk : ⌊θ*q⌋₊ < q := (Nat.floor_lt (by positivity)).mpr
    (mul_lt_of_lt_one_left (by positivity) hu)
  rw [initial_match hk]
  have hh := compare_boxes M N (P:=hit α θ) (Q:=matched q a (initial ⌊θ*q⌋₊))
    (R:=matched q a (edges (θ*q) E)) (fun u h₁ h₂ v h₃ h₄ =>
      arc_agreement hq ht (hc u h₁ h₂ v h₃ h₄))
  have hp := hT.pos
  exact hh.trans ((Nat.cast_le.mpr (matched_le _ _ _ _ _)).trans
    ((products_bound hT hq ha _).trans
      (mul_le_mul_of_nonneg_left (edges_bound _ hE) (by positivity))))

end BeyondBox.SparseSieve
