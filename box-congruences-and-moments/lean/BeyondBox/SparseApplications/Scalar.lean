module

public import BeyondBox.BaseCase.Structured
public import BeyondBox.Sparse.ScalarSets
public import BeyondBox.Slicing.Higher

/-!
# Scalar estimates uniform in the prime and enlargement of the cutoff
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : Finset (ι → ℕ)} {K ε : ℝ} {p : ℕ} [Fact p.Prime]

abbrev ScalarInput (Λ : Finset (ι → ℕ)) (K ε : ℝ) :=
  BaseCase.SetEstimate (Singles ι) Λ (scalarFamily Λ) K ε

def Uniform (Λ : Finset (ι → ℕ)) (K ε : ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset (ZMod p)), (∀ i, (S i).Nonempty) →
    (∀ i, ((S i + S i).card : ℝ) ≤ K * (S i).card) →
    Comparison p (fun i => lifts (S i)) Λ k (B * ((box S).card : ℝ)^ε)

omit [Fintype ι] [DecidableEq ι] in
theorem single_doubling (S : ι → Finset (ZMod p)) (i : ι)
    (h : ((S i + S i).card : ℝ) ≤ K * (S i).card) :
    BaseCase.Doubling (singleSets p (fun j => lifts (S j)) i) K := by
  let _ : DecidableEq (Unit → ZMod p) := Classical.typeDecidableEq _
  let f (x : ZMod p) (_ : Unit) := x
  have hf : Function.Injective f := fun _ _ h => congrFun h ()
  have e : singleSets p (fun j => lifts (S j)) i = (S i).image f := by
    ext z
    simp [singleSets,lifts,image_image,Function.comp_def,f]
  have hsub : (S i).image f + (S i).image f ⊆ (S i + S i).image f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a+b,mem_add.mpr ⟨a,ha,b,hb,rfl⟩,rfl⟩
  rw [BaseCase.Doubling,e,card_image_of_injective _ hf]
  exact le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)) h

theorem uniform (h : ScalarInput Λ K ε) :
    ∃ (k : ℕ) (B : ℝ), 1 ≤ B ∧ Uniform Λ K ε k B := by
  obtain ⟨k,B,h⟩ := h
  refine ⟨k,max 1 B,le_max_left _ _,?_⟩
  intro p hp S hs hd θ ht F E hE hr
  let T := fun i => lifts (S i)
  have hi (i) : Set.InjOn (fun x : ℤ => (x : ZMod p)) (T i) := lifts_inj _
  have hne (i) : (singleSets p T i).Nonempty := ((hs i).image _).image _
  let R (k : ℕ) (y : Values (Singles ι) p) := ∃ x, embed p x = y ∧ Path.Good Λ F k x
  have hR : scalarFamily Λ p R := ⟨F, fun _ _ => Iff.rfl⟩
  obtain ⟨hin,hsub⟩ := embedded hE hi
  have hl : ∀ y ∈ E.image (embed p), R k y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,rfl,hr x hx⟩
  have h' := h p _ hne (fun i => single_doubling S i (hd i)) R hR _ hsub hl _ ht
  have hcard : (box T).card = (box S).card := by simp [card_box,T]
  rw [card_image_iff.mpr hin, single_size hi, single_shape hi,hcard] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (by positivity)) (prod_nonneg fun _ _ => phi_nonneg _ _ _))

theorem Uniform.enlarge {k l : ℕ} {A B : ℝ} (h : Uniform Λ K ε k A)
    (hk : k ≤ l) (ha : A ≤ B) : Uniform Λ K ε l B := by
  intro p hp S hs hd θ ht F E hE hr
  refine (h p S hs hd θ ht F E hE ?_).trans ?_
  · intro x hx
    obtain ⟨hg,hr'⟩ := hr x hx
    refine ⟨hg,?_⟩
    intro q hq hd u hu
    exact hr' q hd u fun i => (hu i).trans hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
    (prod_nonneg fun _ _ => phi_nonneg _ _ _)

open Slicing Curves

set_option maxHeartbeats 450000 in
theorem budgets (m : ℕ) (he : 0 ≤ ε)
    (h₁ : ScalarInput (window (m+1)) K (ε/2))
    (h₂ : ScalarInput (copies (Fin (m+1)) (window (m+1))) K (ε/2)) :
    ∃ (k : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
      S.Nonempty → ((S+S).card : ℝ) ≤ K * S.card →
      Budget p k (m+1) S (B * (S.card : ℝ)^ε) := by
  obtain ⟨k,A,hA,ha⟩ := uniform h₁
  obtain ⟨l,B,_,hb⟩ := uniform h₂
  refine ⟨max k l,max A B,hA.trans (le_max_left _ _),?_⟩
  intro p hp S hs hd
  have hh (i) : (Slicing.sides S i).Nonempty := hs
  have hc := ha.enlarge (le_max_left k l) (le_max_left A B) p (Slicing.sides S) hh (fun _ => hd)
  have hd' := hb.enlarge (le_max_right k l) (le_max_right A B) p
    (fun i => Slicing.sides S i.2) (fun _ => hs) (fun _ => hd)
  have hvol : ((box (Slicing.sides S)).card : ℝ)^(ε/2) = (S.card : ℝ)^ε := by
    rw [card_box]
    unfold Slicing.sides
    rw [prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
    rw [show 2 * (ε / 2) = ε by ring]
  have hv : (box (copied (m+1) (Slicing.sides S))).card =
      (box (fun j : Fin (m+1) × Fin 2 => Slicing.sides S j.2)).card := by
    simp [card_box,copied]
  rw [← hv] at hd'
  have hd'' := (Curves.loss (hA.trans (le_max_left A B)) (div_nonneg he (by norm_num)) hh
    (n := m) (Λ := window (m+1)) hd').2
  rw [hvol] at hc hd''
  exact ⟨hc,hd''⟩

end BeyondBox.SparseApplications
