module

public import BeyondBox.StructuredEnergy.Geometry
public import BeyondBox.ExpansionReduction.Components
public import BeyondBox.ExpansionReduction.Scale

/-!
# Projected-curve input on the lifted sets at the subcritical scale
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {p n d k : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {M ε : ℝ}

def embed (A : Finset (ZMod p)) := A.image (up p)

@[simp] theorem embed_card (A : Finset (ZMod p)) : (embed A).card = A.card :=
  card_image_of_injective _ (up p).injective

theorem embed_diff (A : Finset (ZMod p)) : embed A - embed A ⊆ embed (A-A) := by
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨x-y,sub_mem_sub hx hy,_root_.map_sub _ _ _⟩

theorem geometric_card (A B : Finset (ZMod p)) (F : (Geo p)[X][Y]) :
    (planeSites (embed A) (embed B) F).card = (sites p A B F).card := by
  symm
  refine card_bij (fun x _ => (up p x.1,up p x.2)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩,he⟩
  · intro x _ y _ he
    exact Prod.ext ((up p).injective (congrArg Prod.fst he)) ((up p).injective (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩

def envelope (d : ℕ) := 1 + d + (2*d)^2

def AreaBound (d k : ℕ) (ε M : ℝ) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), 0 < n → n^2 ≤ p →
    Small A (budget k) → Small B (budget k) →
    A.card ≤ budget k*n → B.card ≤ budget k*n →
    ∀ F : (Geo p)[X][Y], PathFree F → BoxDeg F (envelope d) →
      ((planeSites (embed A) (embed B) F).card : ℝ) ≤ M * (n:ℝ)^ε

private theorem area_scale {X C D J : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (hn : 0 < n) (hp : n^2 ≤ p) (hε : 0 < ε)
    (hx : 0 ≤ X) (hb : X ≤ J^2 * (n:ℝ)^2) :
    D * (C*X^(ε/2)*(1+X/p)+2*D^3) ≤
      D * (C*(J^2)^(ε/2)*(1+J^2)+2*D^3) * (n:ℝ)^ε := by
  have hp' : (n:ℝ)^2 ≤ p := by exact_mod_cast hp
  have ht : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have h₁ : X^(ε/2) ≤ (J^2)^(ε/2)*(n:ℝ)^ε := by
    apply (Real.rpow_le_rpow hx hb (by positivity : 0 ≤ ε/2)).trans_eq
    rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)),
      show ((2 : ℕ) : ℝ)*(ε/2) = ε by push_cast; ring]
  have h₂ : X/p ≤ J^2 := (div_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos :
      0 < (p:ℝ))).mpr (hb.trans (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)))
  calc
    _ ≤ D * (C*((J^2)^(ε/2)*(n:ℝ)^ε)*(1+J^2)+2*D^3*(n:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left (add_le_add (by gcongr)
        (le_mul_of_one_le_right (by positivity) ht)) hD
    _ = _ := by ring

theorem area_of_plane (pc : PlaneInput) (d k : ℕ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ AreaBound d k ε M := by
  obtain ⟨C,hC,hpc⟩ := pc (envelope d) (budget k) (ε/2) (by positivity)
  let D := (envelope d : ℝ)
  let J := (budget k : ℝ)
  have hD : 0 < D := by unfold D envelope; positivity
  refine ⟨D * (C*(J^2)^(ε/2)*(1+J^2)+2*D^3), by positivity, ?_⟩
  intro p n hp A B hn hs ha hb ha' hb' F hf hd
  have hX : (A.card:ℝ) * B.card ≤ J^2 * (n:ℝ)^2 := by
    rw [← mul_pow, sq (J * (n:ℝ))]
    unfold J
    exact_mod_cast Nat.mul_le_mul ha' hb'
  rw [geometric_card]
  exact (pathfree_bound (by positivity) (hpc p A B ha hb) hf hd).trans
    (area_scale hD.le hC hn hs hε (by positivity) hX)

theorem input_bound (pc : AreaBound d k ε M) (hn : 0 < n) (hp : n^2 ≤ p)
    (ha : Small A k) (hb : Small B k) (hA : A.card = n) (hB : B.card = n)
    {m : ℕ} (hm : m ≤ envelope d) :
    GeometricBound (embed A) (embed B) m (M*(n:ℝ)^ε) := by
  intro F _ hf hd
  have hk : k ≤ budget k := by unfold budget; omega
  have hbudget : n ≤ budget k*n := Nat.le_mul_of_pos_left _ (by unfold budget; omega)
  exact pc p n A B hn hp (ha.mono hk) (hb.mono hk)
    (hA.le.trans hbudget) (hB.le.trans hbudget) F hf ⟨hd.1.trans hm,hd.2.trans hm⟩

end BeyondBox.StructuredEnergy
