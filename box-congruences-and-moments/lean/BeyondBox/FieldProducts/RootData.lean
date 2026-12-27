module

public import BeyondBox.FieldProducts.Everywhere

/-!
# Ramification data for the independent-field construction
-/

@[expose] public section

noncomputable section

open NumberField IntermediateField Function
open scoped Classical

namespace BeyondBox.FieldProducts


/-- A totally real icosahedral field, labelled by the squarefree support of
its finite ramification. The inertia image has exponent at most two. -/
structure RootData (v : LocalTheory) (n : ℕ) where
  E : Inside
  finite : FiniteDimensional ℚ E
  real : IsTotallyReal E
  ρ : Absolute →* A5
  onto : Surjective ρ
  ker : ρ.ker = E.fixingSubgroup
  support : ∀ p : ℕ, p.Prime → (p ∣ n ↔ ¬v.I p ≤ ρ.ker)
  two : ∀ p : ℕ, p.Prime → ∀ γ ∈ v.I p, ρ γ ^ 2 = 1

/-- Properties required of the fields over the rationals in the final count. -/
def Icosahedral (E : Inside) : Prop :=
  NumberField E ∧ IsTotallyReal E ∧ IsGalois ℚ E ∧ Nonempty (Gal(E/ℚ) ≃* A5)

namespace RootData

variable {v : LocalTheory} {n : ℕ} (r : RootData v n)

theorem icosahedral : Icosahedral r.E := by
  have := r.finite
  have hg : IsGalois ℚ r.E := (InfiniteGalois.normal_iff_isGalois _).mp
    (by rw [← r.ker]; infer_instance)
  let e : Absolute ⧸ r.ρ.ker ≃* Gal(r.E/ℚ) :=
    QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective Closure)
      (r.ker.trans r.E.restrictNormalHom_ker.symm)
  exact ⟨NumberField.of_module_finite ℚ r.E, r.real, hg,
    ⟨e.symm.trans (QuotientGroup.liftEquiv _ r.onto rfl)⟩⟩

theorem arch_le : arch ≤ r.ρ.ker := by
  rw [r.ker, arch, Subgroup.closure_le]
  rintro γ ⟨φ, hφ⟩
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  apply φ.injective
  rw [hφ]
  have := r.real
  have hm := IsTotallyReal.complexEmbedding_isReal (φ.comp r.E.val.toRingHom)
  exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp hm) (⟨x, hx⟩ : r.E)

theorem joint_cyclic (positive : Bool) {N : ℕ} (hN : 2 ≤ N) (hs : Squarefree N)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    IsCyclic ((v.I p).map ((character positive N).prod r.ρ)) := by
  let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
    ⟨signed_not_square positive hN hs⟩
  let K := inside (Quad (signed positive N))
  have : FiniteDimensional ℚ K := inside_finite _
  have := r.finite
  refine v.tame _ _ (K ⊔ r.E) inferInstance ?_ p hp ho ?_
  · rw [fixingSubgroup_sup, ← character_ker positive hN hs, ← r.ker]
    exact fun _ h ↦ Prod.ext (MonoidHom.mem_ker.mp h.1) (MonoidHom.mem_ker.mp h.2)
  · intro γ hγ
    exact Prod.ext (C2_sq (character positive N γ)) (r.two p hp γ hγ)

end RootData

namespace LocalTheory

variable (v : LocalTheory)

def Eligible (n : ℕ) : Prop := Squarefree n ∧ ¬2 ∣ n ∧ Nonempty (RootData v n)

def representation (n : ℕ) : Absolute →* A5 :=
  if h : v.Eligible n then (Classical.choice h.2.2).ρ else 1

theorem rep_eq {n : ℕ} (h : v.Eligible n) :
    v.representation n = (Classical.choice h.2.2).ρ := by
  rw [representation, dite_eq_left h]

def data (positive : Bool) : InertiaData Absolute C2 v.Eligible where
  ρ := v.representation
  χ := character positive
  I := v.I
  realPlace := arch
  sq := fun _ h ↦ h.1
  odd := fun _ h ↦ h.2.1
  onto n _ h := by
    rw [v.rep_eq h]
    exact (Classical.choice h.2.2).onto
  real n _ h := by
    rw [v.rep_eq h]
    exact (Classical.choice h.2.2).arch_le
  support n _ h := by
    rw [v.rep_eq h]
    exact (Classical.choice h.2.2).support
  two n _ h := by
    rw [v.rep_eq h]
    exact (Classical.choice h.2.2).two
  quadratic := fun _ _ _ γ ↦ C2_sq _
  ramified := fun _ hn hs _ hp _ hd ↦ character_ramified v positive hn hs hp hd
  tame n _ h _ hn hs _ hp ho _ := by
    rw [v.rep_eq h]
    exact (Classical.choice h.2.2).joint_cyclic positive hn hs hp ho

end LocalTheory

end BeyondBox.FieldProducts
