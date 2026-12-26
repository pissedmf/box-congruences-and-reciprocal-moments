module

public import BeyondBox.Variance.Counts

/-!
# Ordered factorizations of a common product
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

theorem decode_bound {ι κ : Type*} [Nonempty κ] {s : Finset ι} {t : Finset κ}
    {F : ι → ℝ} {G : κ → ℝ} (l : κ → ι) (hg : ∀ j ∈ t, 0 ≤ G j)
    (h : ∀ i ∈ s, ∃ j ∈ t, l j = i ∧ F i ≤ G j) :
    ∑ i ∈ s, F i ≤ ∑ j ∈ t, G j := by
  choose! u hu he hb using h
  exact inject u (fun i hi j hj hh => (he i hi).symm.trans
    ((congrArg l hh).trans (he j hj))) (fun i hi => hu i hi) hg hb

def boxGrid (T : ℕ) := segmentN T ×ˢ segmentN T

def arrangements (T : ℕ) := (segmentN T).sigma fun b =>
  segmentN b ×ˢ boxGrid (T/b)

abbrev Pattern := Σ _ : ℕ, ℕ × ℕ × ℕ

def decode (p : Pattern) :=
  let b := p.1
  let c := p.2.1
  let a := p.2.2.1
  let z := p.2.2.2
  ((a*b,c*z),(a*c,b*z))

def val (u : ℕ × ℕ) := u.1*u.2

theorem represent {u y : ℕ × ℕ} (hu : u ∈ boxGrid T) (hy : y ∈ boxGrid T)
    (h : val u = val y) (ho : y.1 ≤ u.1) :
    ∃ p ∈ arrangements T, decode p = (u,y) := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := y
  simp only [val,boxGrid,mem_product,seg] at hu hy h ho
  obtain ⟨⟨hi,hI⟩,hj⟩ := hu
  obtain ⟨⟨hk,hK⟩,hl⟩ := hy
  let a := i.gcd k
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hi
  obtain ⟨b,c,hc,hb,he⟩ := Nat.exists_coprime i k
  change i = b*a at hb
  change k = c*a at he
  rw [hb,he] at h ⊢
  rw [he,hb] at ho
  rw [hb] at hi hI
  rw [he] at hk hK
  have hbp := Nat.pos_of_mul_pos_right hi
  have hcp := Nat.pos_of_mul_pos_right hk
  have hc' := (mul_le_mul_iff_left₀ ha).mp ho
  have hjl : b*j = c*l := Nat.eq_of_mul_eq_mul_left ha (by
    simpa only [mul_left_comm,mul_assoc,mul_comm] using h)
  obtain ⟨z,rfl⟩ := hc.dvd_of_dvd_mul_left (show b ∣ c*l by rw [← hjl]; exact dvd_mul_right _ _)
  have hjz : j = c*z := Nat.eq_of_mul_eq_mul_left hbp (by
    simpa only [mul_left_comm,mul_assoc,mul_comm] using hjl)
  refine ⟨⟨b,c,a,z⟩,mem_sigma.mpr ⟨seg.mpr ⟨hbp,(Nat.le_mul_of_pos_right _ ha).trans hI⟩,
    mem_product.mpr ⟨seg.mpr ⟨hcp,hc'⟩,mem_product.mpr ⟨seg.mpr ⟨ha,?_⟩,seg.mpr ⟨?_,?_⟩⟩⟩⟩,?_⟩
  · exact (Nat.le_div_iff_mul_le hbp).mpr (by rwa [mul_comm])
  · exact Nat.pos_of_mul_pos_left hl.1
  · exact (Nat.le_div_iff_mul_le hbp).mpr (by rw [mul_comm]; exact hl.2)
  simp [decode,hjz,mul_comm a]

end Variance

end BeyondBox.Pairs
