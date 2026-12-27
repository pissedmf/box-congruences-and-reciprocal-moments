module

public import BeyondBox.NewPoints.Abel

/-!
# Abel images in a Mordell–Weil lattice and restriction to linear systems
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.MovingSupports
open scoped Classical

namespace BeyondBox.NewPoints

variable {P U V W Y Z : Type} {S : SupportSystem P Y} {h : P → ℝ} {f : P → U}

/-- A free part and a finite torsion label. The square bound expresses
positive definiteness in a fixed basis and comparison with the given
logarithmic height. -/
structure AbelLattice (h : P → ℝ) (f : P → U) where
  rank : ℕ
  torsion : ℕ
  tag : U → Fin torsion
  coord : U → Fin rank → ℤ
  injective : Function.Injective (fun u => (tag u,coord u))
  C : ℝ
  pos : 0 < C
  height : ∀ x i, (coord (f x) i : ℝ)^2 ≤ C * (1 + h x)

/-- A fixed polynomial in the logarithmic height bounds the number of
rational Abel images, including for rank zero. -/
theorem AbelLattice.bound (L : AbelLattice h f) :
    ∃ (D : ℝ) (l : ℕ), 0 < D ∧
      ∀ H : ℝ, 0 ≤ H → ∀ A : Finset P, (∀ x ∈ A, h x ≤ H) →
      ((A.image f).card : ℝ) ≤ D * (1+H)^l := by
  let K := 2*(L.C+1) + 3
  have hc := L.pos
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(L.torsion + 1 : ℝ) * K ^ L.rank,L.rank,by positivity,?_⟩
  intro H hH A ha
  let B := ⌈(L.C + 1) * (1+H)⌉₊
  let I : Finset ℤ := Icc (-(B:ℤ)) B
  have hi : I.card = 2*B + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  let code (u : U) := (L.tag u, L.coord u)
  let box := Fintype.piFinset (fun _ : Fin L.rank => I)
  have hs : (A.image f).image code ⊆ univ ×ˢ box := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    apply mem_product.mpr
    refine ⟨mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    have hsq := (L.height x i).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (ha x hx)) hc.le)
    have hh : |(L.coord (f x) i : ℝ)| ≤ (L.C+1)*(1+H) := by
      have he := sq_nonneg (|(L.coord (f x) i : ℝ)| - 1/2)
      rw [sub_sq,sq_abs] at he
      linarith
    have hle : |(L.coord (f x) i : ℝ)| ≤ B := hh.trans (Nat.le_ceil _)
    rw [abs_le] at hle
    exact mem_Icc.mpr (by exact_mod_cast hle)
  have hm := card_le_card hs
  unfold box at hm
  rw [card_image_of_injective _ L.injective,card_product,card_univ,
    Fintype.card_fin,Fintype.card_piFinset_const,hi] at hm
  have hB : (B:ℝ) < (L.C+1)*(1+H) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hI : ((2*B+1 : ℕ) : ℝ) ≤ K * (1+H) := by
    unfold K
    push_cast
    linarith
  calc
    _ ≤ (L.torsion:ℝ) * ((2*B+1 : ℕ) : ℝ)^L.rank := by exact_mod_cast hm
    _ ≤ (L.torsion+1:ℝ) * (K*(1+H))^L.rank :=
      mul_le_mul (le_add_of_nonneg_right one_pos.le)
        (pow_le_pow_left₀ (by positivity) hI _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_assoc]

/-- On the resolved subvariety of a complete linear system every incidence
condition in a canonical divisor avoiding the fixed locus has the same
hyperplane class. The projection to projective space supplies an effective
ramification divisor. Classes are taken modulo rational linear equivalence. -/
structure Projection (p : Projective V Z W) (w : W) (q k : ℕ) where
  Class : Type
  [add : AddCommGroup Class]
  [scalars : Module ℚ Class]
  K : Class
  H : Class
  system : Class
  incidence : Fin k → Class
  divisors : Set Class
  hyperplane : ∀ i, incidence i = system
  restriction : H = (q:ℚ) • ∑ i, incidence i
  jacobian : K + ((p.dim w : ℚ)+1) • system ∈ divisors
  effectivity : ∀ c : ℚ, K + c • H ∈ divisors → p.effective w c

variable {p : Projective V Z W} {w : W} {q k : ℕ}

theorem Projection.effective (pr : Projection p w q k) (hq : 0 < q) (hk : 0 < k) :
    p.effective w (((p.dim w : ℝ)+1) / (q*k : ℝ)) := by
  let := pr.add
  let := pr.scalars
  let c := ((p.dim w:ℚ)+1)/(q*k:ℚ)
  have hc : (c:ℝ) = ((p.dim w : ℝ)+1)/(q*k:ℝ) := by unfold c; push_cast; rfl
  have hs : pr.H = (q*k:ℚ) • pr.system := by
    rw [pr.restriction]
    simp only [pr.hyperplane,sum_const,card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul]
  rw [← hc]
  apply pr.effectivity
  rw [hs,← mul_smul,show c * (q*k:ℚ) = (p.dim w:ℚ)+1 from
    div_mul_cancel₀ _ (by positivity)]
  exact pr.jacobian

/-- Independent input data for the refined estimate. In particular,
no cardinality bound on the Abel images is assumed here. -/
structure AbelGeometry (S : SupportSystem P Y) (h : P → ℝ) (p : Projective V Z W)
    (U : Type) (k : ℕ) where
  div : P → V
  pic : V → U
  slice : Y → U → Z
  q : ℕ
  C : ℝ
  D : ℝ
  pos : 0 < q
  large : 2 ≤ C
  fibres : 0 < D
  finite : ∀ A : Finset P, ∀ v, (∀ x ∈ A, div x = v) → (A.card : ℝ) ≤ D
  compare : ∀ x, p.height (div x) ≤ C * Real.exp (q * h x)
  on_slice : ∀ y x, x ∈ S.points y → div x ∈ p.points (slice y (pic (div x)))
  bezout : ∀ B, ∃ L, ∀ y, S.degree y ≤ B → ∀ u, p.degree (slice y u) ≤ L
  dimension : ∀ y u w, w ∈ p.subs (slice y u) → p.dim w ≤ S.dim y
  projection : ∀ y u w, w ∈ p.subs (slice y u) → Nonempty (Projection p w q k)
  lattice : AbelLattice h (pic ∘ div)

def AbelGeometry.data (a : AbelGeometry S h p U k) (hk : 0 < k) : Abel S h p U k where
  div := a.div
  pic := a.pic
  slice := a.slice
  q := a.q
  C := a.C
  D := a.D
  pos := Nat.cast_pos.mpr a.pos
  degree_rat := ⟨(a.q:ℚ)*k,by push_cast; rfl⟩
  large := a.large
  fibres := a.fibres
  finite := a.finite
  compare := a.compare
  on_slice := a.on_slice
  bezout := a.bezout
  dimension := a.dimension
  projection y u w hw := (a.projection y u w hw).elim (fun pr => pr.effective a.pos hk)
  mordellWeil := a.lattice.bound

end BeyondBox.NewPoints
