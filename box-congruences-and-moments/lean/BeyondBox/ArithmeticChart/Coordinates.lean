module

public import BeyondBox.Specialization.Present
public import BeyondBox.ArithmeticChart.Cost

/-!
# The coordinate space of a measured polynomial chart
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Sparse BeyondBox.Specialization BeyondBox.Specialization.Chart
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {ι : Type*} {D K : ι → Type*}
  {G : Chart K} {A B : Type*} [CommRing A] [CommRing B]

/-- Include one variable for each matrix entry, even on a block of width one. -/
abbrev Vars (G : Chart K) (D : ι → Type*) :=
  G.Param ⊕ (Σ i, K i) ⊕ (Σ i, D i × K i)


def point [∀ i, Fintype (D i)] (x : Vars G D → A) : G.Point D A where
  u i := {
    toFun := fun v j => ∑ d, (v d : A) * x (.inr (.inr ⟨i,d,j⟩))
    map_zero' := by funext; simp
    map_add' := by intros; funext; simp [add_mul,sum_add_distrib]
  }
  b i j := x (.inr (.inl ⟨i,j⟩))
  c e := x (.inl e)

def read [∀ i, DecidableEq (D i)] (y : G.Point D A) : Vars G D → A
  | .inl e => y.c e
  | .inr (.inl ⟨i,j⟩) => y.b i j
  | .inr (.inr ⟨i,d,j⟩) => y.u i (Pi.single d 1) j

theorem point_post [∀ i, Fintype (D i)] (g : A →+* B) (x : Vars G D → A) :
    (point x).postcompose g = point (g ∘ x) := by
  have h : ((point x).postcompose g).u = (point (g ∘ x)).u := by
    funext i
    apply AddMonoidHom.ext
    intro v
    funext j
    simp [Point.postcompose,push,point]
  exact congrArg (fun u => Point.mk u (point (g ∘ x)).b (point (g ∘ x)).c) h

variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

@[simp] theorem read_point (x : Vars G D → A) : read (point x) = x := by
  funext i
  rcases i with e | (⟨i,j⟩ | ⟨i,d,j⟩)
  · rfl
  · rfl
  simp [read,point,Pi.single_apply]

@[simp] theorem point_read (y : G.Point D A) : point (read y) = y := by
  have he : (point (read y)).u = y.u := by
    funext i
    apply AddMonoidHom.ext
    intro v
    funext j
    have h : ∑ d, v d • (Pi.single d (1 : ℤ) : D i → ℤ) = v := by
      simp_rw [← Pi.single_zsmul,zsmul_eq_mul,mul_one]
      exact univ_sum_single v
    have e := congrArg (fun w => y.u i w j) h
    simp only [map_sum,Finset.sum_apply,map_zsmul] at e
    simp only [Pi.smul_apply,zsmul_eq_mul] at e
    exact e
  exact congrArg (fun u => Point.mk u y.b y.c) he

def universal (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)] :
    G.Point D (Form (Vars G D)) :=
  point X

omit [∀ i, DecidableEq (D i)] in
theorem specialize (x : Vars G D → A) :
    (universal G D).postcompose (evaluate x) = point x := by
  rw [universal,point_post]
  have he : (evaluate x) ∘ X = x := funext (eval₂Hom_X' _ x)
  rw [he]

variable [Fintype ι] [DecidableEq ι] {p k : ℕ} {s : ∀ i, Widths (D i)} {a : Maps D K p}
  {E : Finset (Digits D)}

omit [Fintype ι] [DecidableEq ι] in
theorem at_slot (J : G.Selection s a E k) (x : Vars G D → A) (j : Slot s a E) :
    evaluate x (J.atSlot (universal G D) j) = J.atSlot (point x) j := by
  rw [← Selection.atSlot_map, specialize]

def equations (G : Chart K) (E : Finset (Digits D)) : Finset (Form (Vars G D)) :=
  (E ×ˢ G.eqs).image fun z => (universal G D).atSite z.1 z.2


omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (D i)] in
theorem mem_locus (x : Vars G D → A) :
    x ∈ locus (equations G E) A ↔ (point x).Closed E := by
  simp only [locus,equations,Set.mem_ofPred_eq,forall_mem_image,Prod.forall,
    mem_product,← Point.atSite_map, specialize,Point.Closed]
  exact ⟨fun h v hv f hf => h v f ⟨hv,hf⟩,fun h v f ⟨hv,hf⟩ => h v hv f hf⟩

end BeyondBox.ArithmeticChart
