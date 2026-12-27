module

public import BeyondBox.SparseApplications.Blocks

/-!
# Applying the measured comparison on repeated sets and repeated digit grids
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

variable {α ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {W D : J → Type*} [∀ j, Fintype (W j)] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {p k n : ℕ} [Fact p.Prime]
  {A K ε : ℝ} {L : Layout ι W Λ}

/-- The amplification only needs a tuple comparison with nonnegative
loss A. The coefficient is enlarged once, before taking the power. -/
theorem price {A M Φ ε : ℝ} (hM : 1 ≤ M) (hΦ : 1 ≤ Φ) (hε : 0 ≤ ε)
    (n : ℕ) :
    Φ ≤ max 1 A * M^ε * Φ ∧
    A * (M^(n+1))^ε * Φ^(n+1) ≤ (max 1 A * M^ε * Φ)^(n+1) := by
  have hA : 1 ≤ max 1 A := le_max_left _ _
  have h := Real.one_le_rpow hM hε
  refine ⟨le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le hA h),?_⟩
  rw [mul_pow,mul_pow,← Real.rpow_natCast_mul (by positivity : 0 ≤ M),
    mul_comm (↑(n+1) : ℝ) ε,Real.rpow_mul_natCast (by positivity : 0 ≤ M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_self_pow₀ hA (Nat.succ_ne_zero _))) (by positivity))
    (by positivity)

def stack (e : ℕ) {U : J → Type*} (x : α → ∀ j, U j) (v : Fin e → α)
    (i : Fin e × J) := x (v i.1) i.2

omit [Fintype J] [DecidableEq J] in
theorem repeat_inj {U : J → Type*} {x : α → ∀ j, U j} (hx : Function.Injective x) (e : ℕ) :
    Function.Injective (stack e x) := by
  intro v w h
  exact funext fun i => hx (funext fun j => congrFun h (i,j))

omit [DecidableEq J] in
theorem set_price {S : Sets W p} (hs : ∀ i, (S i).Nonempty) :
    1 ≤ size S ∧ 1 ≤ shape S θ := by
  exact ⟨one_le_prod₀ fun i _ => Nat.one_le_cast.mpr (hs i).card_pos,
    one_le_prod₀ fun i _ => one_le_phi (hs i) _ _⟩

def SetInput (L : Layout ι W Λ) (e : ℕ) (K ε : ℝ) :=
  SetEstimate (repeatBlock (Fin e) W) (copies (Fin e) Λ)
    (equations (layout (Fin e) L)) K ε

def DigitInput (L : Layout ι W Λ) (D : J → Type*) [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (D j)] (e : ℕ) (ε : ℝ) :=
  ∃ (k : ℕ) (A : ℝ), GridEstimate (repeatBlock (Fin e) D)
    (equations (layout (Fin e) L)) (copies (Fin e) Λ) ε k A (fun _ _ => True)

theorem set_tuples (hε : 0 ≤ ε) (h : SetInput L (n+1) K ε) :
    ∃ (k : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Sets W p),
      (∀ i, (S i).Nonempty) → (∀ i, Doubling (S i) K) →
      ∀ E ⊆ Fintype.piFinset S, ∀ θ, Admissible Λ θ →
      TupleBound L.Γ k (n+1) (L.read ∘ (Subtype.val : E → Values W p))
        (A * size S^ε * shape S θ) := by
  obtain ⟨k,A,h⟩ := h
  refine ⟨k,max 1 A,le_max_left _ _,?_⟩
  intro p hp S hs hd E he θ ht Q hQ T hT
  let S' : Sets (repeatBlock (Fin (n+1)) W) p := fun i => S i.2
  let x := stack (n+1) (Subtype.val : E → Values W p)
  let R (k) y := Root Q ((layout (Fin (n+1)) L).read y) ∧ Rigid Q k ((layout (Fin (n+1)) L).read y)
  have hR : equations (layout (Fin (n+1)) L) p R := ⟨Q,hQ,fun _ _ => Iff.rfl⟩
  have hm : T.image x ⊆ Fintype.piFinset S' := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (he (v i.1).property) i.2
  have hu (y) (hy : y ∈ T.image x) : R k y := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hT v hv
  have hb := h p S' (fun _ => hs _) (fun _ => hd _) R hR _ hm hu _ (weights ht)
  have hvol : size S' = size S^(n+1) := by
    rw [size,Fintype.prod_prod_type]
    change (∏ _ : Fin (n+1), size S) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have hshape : shape S' (fun i => θ i.2) = shape S θ^(n+1) := by
    rw [shape,Fintype.prod_prod_type]
    change (∏ _ : Fin (n+1), shape S θ) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have hin : Function.Injective x := repeat_inj Subtype.val_injective _
  rw [card_image_of_injective _ hin,hvol,hshape] at hb
  exact hb.trans (price (set_price (θ := θ) hs).1 (set_price (θ := θ) hs).2 hε n).2

theorem digit_tuples (hε : 0 ≤ ε) (h : DigitInput L D (n+1) ε) :
    ∃ (k : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ (p : ℕ) [Fact p.Prime] (s : ∀ i, Widths (D i))
      (a : Maps D W p) (b : Values W p), ∀ E ⊆ productGrid s, ∀ θ, Admissible Λ θ →
      TupleBound L.Γ k (n+1) (L.read ∘ observe a b ∘ (Subtype.val : E → Digits D))
        (A * volumeOf s^ε * flatProduct s a θ) := by
  obtain ⟨k,A,h⟩ := h
  refine ⟨k,max 1 A,le_max_left _ _,?_⟩
  intro p hp s a b E he θ ht Q hQ T hT
  let s' : ∀ i, Widths (repeatBlock (Fin (n+1)) D i) := fun i => s i.2
  let a' : Maps (repeatBlock (Fin (n+1)) D) (repeatBlock (Fin (n+1)) W) p :=
    fun i => a i.2
  let b' : Values (repeatBlock (Fin (n+1)) W) p := fun i => b i.2
  let x := stack (n+1) (Subtype.val : E → Digits D)
  let R (k) y := Root Q ((layout (Fin (n+1)) L).read y) ∧ Rigid Q k ((layout (Fin (n+1)) L).read y)
  have hR : equations (layout (Fin (n+1)) L) p R := ⟨Q,hQ,fun _ _ => Iff.rfl⟩
  have hm : T.image x ⊆ productGrid s' := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (he (v i.1).property) i.2
  have hu (y) (hy : y ∈ T.image x) : R k (observe a' b' y) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hT v hv
  have hb := h p s' trivial a' b' R hR _ hm hu _ (weights ht)
  have hvol : volumeOf s' = volumeOf s^(n+1) := by
    rw [volume_eq,Fintype.prod_prod_type]
    rw [volume_eq s]
    change (∏ _ : Fin (n+1), ∏ j, ((s j).grid.card : ℝ)) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have hshape : flatProduct s' a' (fun i => θ i.2) = flatProduct s a θ^(n+1) := by
    rw [flatProduct,Fintype.prod_prod_type]
    change (∏ _ : Fin (n+1), flatProduct s a θ) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have hin : Function.Injective x := repeat_inj Subtype.val_injective _
  rw [card_image_of_injective _ hin,hvol,hshape] at hb
  exact hb.trans (price (volume_pos s) (flat_one s a θ) hε n).2

end Weighted

end BeyondBox.SparseApplications
