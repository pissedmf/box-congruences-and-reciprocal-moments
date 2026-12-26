module

public import BeyondBox.Cone.Specialization

/-!
# Elimination by contraction of normalized charts
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset BoxMoments
open scoped Classical

namespace BeyondBox.Cone

variable {R ι : Type} [CommRing R] [Fintype ι] {K : ℕ}

variable (E : Equations R ι K) {M : Type} [Field M] [IsAlgClosed M] {φ : R →+* M}

def chart (E : Equations R ι K) (s : Index ι K) :=
  Ideal.span (insert (X s - 1) E)

def obstruction := ⨅ s : Index ι K, (chart E s).comap C

omit [Fintype ι] in
theorem vanishes (hs : Stable E) (h : Admits E φ) : obstruction E ≤ RingHom.ker φ := by
  obtain ⟨a,ha,s,hv⟩ := h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a s)⁻¹ (Nat.succ_pos s.2.val)
  have he : chart E s ≤ RingHom.ker (eval₂Hom φ (scale a t)) := by
    rw [chart,Ideal.span_le,Set.insert_subset_iff]
    refine ⟨?_,fun p hp => RingHom.mem_ker.mpr (hs M _ _ ha t p hp)⟩
    simp [RingHom.mem_ker,scale,ht,mul_inv_cancel₀ hv]
  intro b hb
  have h₁ : C b ∈ chart E s := Ideal.mem_iInf.mp hb s
  have h₂ := RingHom.mem_ker.mp (he h₁)
  rwa [RingHom.mem_ker,← eval₂Hom_C (f := φ) (g := scale a t)]

theorem projects (hs : Stable E) (s : Index ι K)
    (h : (chart E s).comap C ≤ RingHom.ker φ) : Admits E φ := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q,hQ,hp,hl⟩ := Ideal.exists_ideal_comap_le_prime _ _ h
  obtain ⟨ψ,hψ⟩ := Witness.geometric Q
  rw [← hψ] at hQ hl
  rw [ge_iff_le,chart,Ideal.span_le,Set.insert_subset_iff] at hQ
  apply closed hs (f := ψ.comp C) hl
  refine ⟨ψ ∘ X,fun P hP => ?_,s,?_⟩
  · have he : eval₂Hom (ψ.comp C) (ψ ∘ X) = ψ := by
      apply ringHom_ext
      · intro r
        rw [eval₂Hom_C]
        rfl
      intro i
      simp
    exact he.symm ▸ RingHom.mem_ker.mp (hQ.2 hP)
  have he := RingHom.mem_ker.mp hQ.1
  rw [map_sub,map_one,sub_eq_zero] at he
  simp [he]

theorem criterion (hs : Stable E) :
    Admits E φ ↔ obstruction E ≤ RingHom.ker φ := by
  refine ⟨vanishes E hs,fun h => ?_⟩
  by_contra hn
  have ht (s : Index ι K) : ∃ b ∈ (chart E s).comap C, b ∉ RingHom.ker φ :=
    not_le_iff_exists_mem_notMem.mp (fun he => hn (projects E hs s he))
  choose b hb he using ht
  have hh : (∏ s, b s) ∈ obstruction E := by
    rw [obstruction,Ideal.mem_iInf]
    intro s
    obtain ⟨t,ht⟩ := dvd_prod_of_mem b (mem_univ s)
    rw [ht]
    exact Ideal.mul_mem_right _ _ (hb s)
  have hz := RingHom.mem_ker.mp (h hh)
  rw [map_prod] at hz
  exact (prod_ne_zero_iff.mpr fun s _ => fun hv => he s (RingHom.mem_ker.mpr hv)) hz

variable [IsNoetherianRing R]

def tests (E : Equations R ι K) : Finset R :=
  (Ideal.fg_of_isNoetherianRing (obstruction E)).choose

theorem finite_test (hs : Stable E) :
    ¬ Admits E φ ↔ ∃ b ∈ tests E, φ b ≠ 0 := by
  have hg : Ideal.span (tests E : Set R) = obstruction E :=
    (Ideal.fg_of_isNoetherianRing (obstruction E)).choose_spec
  rw [criterion E hs,← hg,Ideal.span_le]
  simp [Set.subset_def,RingHom.mem_ker]

end BeyondBox.Cone
