module

public import BeyondBox.SparseApplications.Onto
public import BeyondBox.Slicing.Higher

/-!
# From geometric curve facts to the scalar and measured interfaces
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

variable {ι α : Type*} {p k d r : ℕ} [Fact p.Prime] {F : Equations ι p}
  {P f : ι → Poly p} {x : ι → ZMod p}

def geometricPoints (F : Equations ι p) : Set (ι → Closure p) :=
  {x | ∀ Q ∈ F, MvPolynomial.eval₂Hom (algebraMap (ZMod p) (Closure p)) x Q = 0}

def geometricPoint (x : ι → ZMod p) : ι → Closure p :=
  fun j => algebraMap (ZMod p) (Closure p) (x j)

theorem geometric_injective : Function.Injective (geometricPoint (p := p) (ι := ι)) := by
  intro x y h
  exact funext fun j => (algebraMap (ZMod p) (Closure p)).injective (congrFun h j)

theorem geometric_root (hx : Root F x) : geometricPoint x ∈ geometricPoints F := by
  intro Q hQ
  have h := congrArg (algebraMap (ZMod p) (Closure p)) (hx Q hQ)
  rw [map_zero] at h
  change (algebraMap (ZMod p) (Closure p)) (MvPolynomial.eval₂Hom (RingHom.id (ZMod p)) x Q) = 0 at h
  rw [MvPolynomial.map_eval₂Hom,RingHom.comp_id] at h
  exact h

theorem geometric_path (hf : OnPath F k x f) (h : Geometric.Nonconstant f) :
    Geometric.Path (geometricPoints F) f := by
  refine ⟨h,fun t Q hQ => ?_⟩
  let φ := evalRingHom t
  let i := algebraMap (ZMod p) (Closure p)
  have he : φ.comp (C.comp i) = i := by ext z; simp [φ]
  have h' := congrArg φ (hf.2.2 Q hQ)
  rw [map_zero,MvPolynomial.map_eval₂Hom,he] at h'
  exact h'

theorem rigid_of_no_path (h : ¬∃ f, Geometric.Path (geometricPoints F) f) :
    Rigid F k x := by
  intro f hf j
  by_contra hn
  exact h ⟨f,geometric_path hf ⟨j,Nat.pos_of_ne_zero hn⟩⟩

/-- Geometric normalization and genus data. A polynomial parametrization
with rational inverse extends to a finite birational map from the line.
The singularity bound and the degree of the hyperplane divisor are
geometric inputs, independent of the grid and the cutoff. -/
structure CurveData (F : Equations ι p) (d r : ℕ) where
  curve : Geometric.Curve (geometricPoints F)
  singular : Finset (ι → Closure p)
  finite : singular.card ≤ r
  genus : ℕ
  places : ℕ
  invariants : ∀ P, Geometric.OnePlace (geometricPoints F) P →
    genus = 0 ∧ places = 1
  unique : ∀ P, Geometric.OnePlace (geometricPoints F) P →
    ∀ t u, Geometric.atPoint P t ∉ singular →
      Geometric.atPoint P t = Geometric.atPoint P u → t = u
  divisor : ∀ P, Geometric.OnePlace (geometricPoints F) P →
    (∀ (I : Finset ι) (b : ι → Closure p), (∑ j ∈ I, C (b j) * P j).natDegree ≤ d) ∧
    ∃ (I : Finset ι) (b : ι → Closure p), (∑ j ∈ I, C (b j) * P j).natDegree = d

variable (G : CurveData F d r)

theorem CurveData.hyperplane (G : CurveData F d r)
    (P : ι → Poly p) (hP : Geometric.OnePlace (geometricPoints F) P) :
    (∀ i, (P i).natDegree ≤ d) ∧ ∃ i, (P i).natDegree = d := by
  obtain ⟨hle,I,b,hb⟩ := G.divisor P hP
  have hu (i) : (P i).natDegree ≤ d := by simpa using hle {i} (fun _ => 1)
  refine ⟨hu,?_⟩
  by_contra! hn
  obtain ⟨i,hi⟩ := hP.1.1
  have hd : 0 < d := hi.trans_le (hu i)
  have ht : (∑ j ∈ I, C (b j) * P j).natDegree ≤ d-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_C_mul_le _ _).trans
      (by have := lt_of_le_of_ne (hu j) (hn j); omega))
  omega

theorem CurveData.rigid (h : G.genus ≠ 0 ∨ G.places ≠ 1) : Rigid F k x := by
  apply rigid_of_no_path
  rw [Geometric.classification G.curve]
  rintro ⟨P,hP⟩
  obtain ⟨hg,hends⟩ := G.invariants _ hP
  exact h.elim (· hg) (· hends)

theorem CurveData.parameter (hP : Geometric.OnePlace (geometricPoints F) P)
    (k : ℕ) (z : α → ι → ZMod p) (hz : ∀ a, Root F (z a))
    (hs : ∀ a, geometricPoint (z a) ∉ G.singular) :
    ∃ u, Parametrized F k z u P := by
  choose u hu using fun a => Geometric.onto G.curve hP.1 _ (geometric_root (hz a))
  refine ⟨u,hz,fun a j => (congrFun (hu a) j).symm,fun a f hf => ?_⟩
  by_cases h : Geometric.Nonconstant f
  · obtain ⟨g,hg⟩ := hP.2.2 _ (geometric_path hf h)
    refine ⟨g,Eq.symm ?_,fun j => (hg j).symm⟩
    apply G.unique _ hP
    · rw [hu]
      exact hs _
    rw [hu]
    funext j
    rw [Geometric.atPoint,← eval_comp,hg,hf.2.1]
    rfl
  refine ⟨C (u a),eval_C,fun j => ?_⟩
  have hj : (f j).natDegree = 0 :=
    Nat.eq_zero_of_not_pos (fun hh => h ⟨j,hh⟩)
  rw [comp_C,show eval (u a) (P j) = _ from congrFun (hu a) j]
  change f j = C (algebraMap (ZMod p) (Closure p) (z a j))
  rw [← hf.2.1,← coeff_zero_eq_eval_zero]
  exact eq_C_of_natDegree_eq_zero hj

theorem CurveData.remove [Fintype ι] [DecidableEq ι] (G : CurveData F d r) (hP : Geometric.OnePlace (geometricPoints F) P)
    (k : ℕ) {E : Finset (ι → ZMod p)} (he : ∀ x ∈ E, Root F x) :
    ∃ X ⊆ E, (E \ X).card ≤ r ∧ ∃ u, Parametrized F k (Subtype.val : X → _) u P := by
  let X := E.filter fun x => geometricPoint x ∉ G.singular
  have hx := filter_subset (fun x => geometricPoint x ∉ G.singular) E
  refine ⟨X,hx,?_,G.parameter hP k Subtype.val (fun a => he _ (hx a.property))
    (fun a => (mem_filter.mp a.property).2)⟩
  refine le_trans ?_ G.finite
  rw [← card_image_of_injective (E \ X) geometric_injective]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  obtain ⟨he',h⟩ := mem_sdiff.mp hx'
  by_contra hn
  exact h (mem_filter.mpr ⟨he',hn⟩)

theorem ordinary {F : Equations (Fin 2) p} (G : CurveData F d r)
    {linear : Bool} (h : G.places = 1 → linear = true)
    (hf : ∀ Q ∈ F, Q.totalDegree ≤ d)
    {E : Finset (Fin 2 → ZMod p)} (he : ∀ x ∈ E, Root F x) :
    Slicing.Ordinary p k d r linear E := by
  refine ⟨F,hf,?_⟩
  by_cases hp : ∃ f, Geometric.Path (geometricPoints F) f
  · obtain ⟨P,hP⟩ := (Geometric.classification G.curve).mp hp
    obtain ⟨X,hx,hr,u,hu⟩ := G.remove hP k he
    exact Or.inr ⟨h (G.invariants P hP).2,X,hx,hr,u,P,hu,(G.hyperplane P hP).2⟩
  exact Or.inl fun x hx => ⟨he _ hx,rigid_of_no_path hp⟩

end BeyondBox.SparseApplications
