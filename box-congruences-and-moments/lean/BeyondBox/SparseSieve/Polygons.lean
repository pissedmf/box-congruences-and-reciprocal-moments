module

public import BeyondBox.SparseSieve.Arcs
public import BeyondBox.SparseSieve.Powers
public import Mathlib.NumberTheory.Real.Irrational
public import BeyondBox.ApproxPath.Polygon

/-!
# Finite polygon transfer to one signed initial rectangle
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open BeyondBox.Pairs.Limit BeyondBox.ApproxPath

def symmetricHit (α θ : ℝ) (w : ℕ) : Prop :=
  ∃ k : ℤ, |α*w-k| ≤ θ

def multipliers : Finset ℤ := {1,2,4,-1,-2,-4}

def signs : Finset ℤ := {1,-1}

theorem sign_cases {σ : ℤ} (h : σ ∈ signs) : σ = 1 ∨ σ = -1 := by simpa [signs] using h

theorem multiplier_bound {j : ℤ} (h : j ∈ multipliers) : |(j:ℝ)| ≤ 4 := by
  simp [multipliers] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

variable {α θ : ℝ} {j w : ℕ}

theorem split_arcs (hα : Irrational α) (hj : 0 < j) (hw : 0 < w) :
    symmetricHit α θ (j*w) ↔ hit (j*α) θ w ∨ hit (-(j:ℝ)*α) θ w := by
  constructor
  · rintro ⟨k,hk⟩
    have hn : α*(j*w:ℕ) - k ≠ 0 :=
      sub_ne_zero.mpr ((hα.mul_natCast (Nat.mul_pos hj hw).ne').ne_int _)
    rw [abs_le,Nat.cast_mul] at hk
    rw [Nat.cast_mul] at hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact Or.inr ⟨-k,by push_cast; linarith,by push_cast; linarith⟩
    · exact Or.inl ⟨k,by linarith,by linarith⟩
  · rintro (⟨k,h₁,h₂⟩|⟨k,h₁,h₂⟩)
    · exact ⟨k,by rw [Nat.cast_mul,abs_le]; constructor <;> linarith⟩
    · exact ⟨-k,by rw [Nat.cast_mul,Int.cast_neg,abs_le]; constructor <;> linarith⟩

theorem hit_disjoint (hθ : 2*θ < 1) (w : ℕ) (a : ℝ)
    (h : hit a θ w) (h' : hit (-a) θ w) : False := by
  obtain ⟨k,h₁,h₂⟩ := h
  obtain ⟨l,h₃,h₄⟩ := h'
  have he : (k:ℝ) + l < 0 := by linarith
  have hf : (-1:ℝ) < (k:ℝ) + l := by linarith
  have hg : k+l < 0 := by exact_mod_cast he
  have hh : -1 < k+l := by exact_mod_cast hf
  omega

def boxCount (α θ X x y : ℝ) : ℝ :=
  (rectangle (hit α θ) ⌊x*X⌋₊ ⌊y*X⌋₊).card

theorem split_count (hα : Irrational α) (hj : 0 < j) (hθ : 2*θ < 1)
    (X x y : ℝ) :
    ((rect (fun w => symmetricHit α θ (j*w)) X x y).card : ℝ) =
      boxCount (j*α) θ X x y + boxCount (-(j:ℝ)*α) θ X x y := by
  let f (a : ℝ) := rectangle (hit a θ) ⌊x*X⌋₊ ⌊y*X⌋₊
  have he : rect (fun w => symmetricHit α θ (j*w)) X x y =
      f (j*α) ∪ f (-(j:ℝ)*α) := by
    ext ⟨u,v⟩
    simp only [mem_rect,mem_union,f,mem_rectangle]
    constructor
    · rintro ⟨⟨hu,h₁⟩,⟨hv,h₂⟩,h⟩
      rcases (split_arcs hα hj (Nat.mul_pos hu hv)).mp h with hl|hr
      · exact Or.inl ⟨hu,h₁,hv,h₂,hl⟩
      · exact Or.inr ⟨hu,h₁,hv,h₂,hr⟩
    · rintro (⟨hu,h₁,hv,h₂,h⟩|⟨hu,h₁,hv,h₂,h⟩)
      · exact ⟨⟨hu,h₁⟩,⟨hv,h₂⟩,(split_arcs hα hj (Nat.mul_pos hu hv)).mpr (Or.inl h)⟩
      · exact ⟨⟨hu,h₁⟩,⟨hv,h₂⟩,(split_arcs hα hj (Nat.mul_pos hu hv)).mpr (Or.inr h)⟩
  have dh : Disjoint (f (j*α)) (f (-(j:ℝ)*α)) := by
    rw [neg_mul,disjoint_left]
    intro x h h'
    exact hit_disjoint hθ _ _ (mem_filter.mp h).2 (mem_filter.mp h').2
  rw [he,card_union_of_disjoint dh,Nat.cast_add]
  rfl

theorem polygon_bound {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hα : Irrational α) (hθ : 2*θ < 1) {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ j ∈ multipliers, ∀ x ∈ gridSites m, ∀ y ∈ gridSites m,
      0 < x → 0 < y → x ≤ 2 → y ≤ 2 →
      |boxCount (j * α) θ N x y - A*(x*y)| ≤ E) :
    |((pairs (symmetricHit α θ) N).card:ℝ) - A| ≤ 5*(2*A/m + 4*m*(2*E)) := by
  have hg : GridRectangles m (symmetricHit α θ) N (2*A) (2*E) := by
    intro j hj x hx y hy hx' hy' hx'' hy''
    have h₀ : 0 < j ∧ (j:ℤ) ∈ multipliers ∧ -(j:ℤ) ∈ multipliers := by
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> norm_num [multipliers]
    have h₁ := abs_le.mp (h _ h₀.2.1 _ hx _ hy hx' hy' hx'' hy'')
    have h₂ := abs_le.mp (h _ h₀.2.2 _ hx _ hy hx' hy' hx'' hy'')
    push_cast at h₁ h₂
    rw [split_count hα h₀.1 hθ,abs_le]
    constructor <;> linarith
  have hh := hg.pair_bound hN hm (by positivity) (by positivity)
  rwa [show 2*A/2 = A by ring] at hh

def RectangleFailure (α θ A E : ℝ) (N : ℕ) (j : ℤ) (x y : ℝ) (σ : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ x ≤ 2 ∧ y ≤ 2 ∧
  E < (σ:ℝ) * (boxCount (j * α) θ N x y - A*(x*y))

theorem failure_witness {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hα : Irrational α) (hθ : 2*θ < 1) {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : 5*(2*A/m + 4*m*(2*E)) < |((pairs (symmetricHit α θ) N).card:ℝ) - A|) :
    ∃ j ∈ multipliers, ∃ x ∈ gridSites m, ∃ y ∈ gridSites m,
      ∃ σ ∈ signs, RectangleFailure α θ A E N j x y σ := by
  by_contra hn
  refine h.not_ge (polygon_bound hN hm hα hθ hA hE ?_)
  intro j hj x hx y hy hx₁ hy₁ hx₂ hy₂
  rw [abs_le]
  constructor
  · by_contra! h'
    exact hn ⟨j,hj,x,hx,y,hy,-1,by simp [signs],hx₁,hy₁,hx₂,hy₂,
      by push_cast; linarith⟩
  · by_contra! h'
    exact hn ⟨j,hj,x,hx,y,hy,1,by simp [signs],hx₁,hy₁,hx₂,hy₂,
      by push_cast; linarith⟩

end BeyondBox.SparseSieve
