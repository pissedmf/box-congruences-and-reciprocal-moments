module

public import BeyondBox.TwistCensus.Coordinates
public import BeyondBox.TwistFrames.Colors
public import BeyondBox.TwistRootBounds.Main

/-!
# The rational branch vectors and good prime reduction
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames BeyondBox.TwistRootBounds
open scoped Classical

namespace BeyondBox.TwistCensus

namespace Branch

abbrev I (A B : ℤ) := Option ↥(finiteBranches A B)

variable {A B : ℤ} {p k : ℕ}

lemma count (A B : ℤ) : Fintype.card (I A B) = branchCount A B := by
  simp [I,branchCount]

def vec : I A B → Vec
  | none => (1,0)
  | some t => signed t.val true

lemma prim (i : I A B) : VPrim (vec i) := by
  cases i with
  | none => simp [vec,VPrim]
  | some t => exact (signed_regular t.val true).1

lemma zero (i : I A B) : Q A B (vec i) = 0 := by
  cases i with
  | none => simp [vec,Q]
  | some t =>
    have ht := (branches_exact A B t.val).mp t.property
    rw [vec,signed_value]
    have he : (rawQ A B t.val : ℚ) = 0 := by rw [rawQ_homogeneous,ht,mul_zero]
    exact_mod_cast he

lemma separated {i j : I A B} (h : i ≠ j) : cross (vec i) (vec j) ≠ 0 := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some t => simp [cross,vec,signed,t.val.den_ne_zero]
  | some t =>
    cases j with
    | none => simp [cross,vec,signed,t.val.den_ne_zero]
    | some u =>
      rw [vec,vec]
      exact cross_ne (signed_regular _ _) (signed_regular _ _) (by rw [signed_side,signed_side])
        (fun he => h (congrArg some (Subtype.ext (by
          simpa only [signed_arg] using congrArg arg he))))

lemma nonzero (i : I A B) {v : Vec} (hv : VPrim v) (hq : 0 < Q A B v) :
    cross v (vec i) ≠ 0 := by
  have hb : v.2 ≠ 0 := fun e => hq.ne' (by simp [Q,e])
  cases i with
  | none => simpa [vec,cross] using hb
  | some t =>
    intro h
    have he : arg v = arg (signed t.val true) := by
      rw [arg,arg,div_eq_div_iff (by exact_mod_cast hb)
        (by exact_mod_cast (signed_regular t.val true).2)]
      unfold cross at h
      rw [vec] at h
      exact_mod_cast sub_eq_zero.mp h
    rw [signed_arg] at he
    have hQ := raw_eq (A := A) (B := B) (show regular v from ⟨hv,hb⟩)
    rw [he, ← signed_value _ _ _ true] at hQ
    exact hq.ne' (hQ.symm.trans (zero (some t)))

/-- Excluding the prime divisors of the finitely many nonzero
determinants separates all of the integral branch representatives. -/
def bad (A B : ℤ) :=
  (disc A B).natAbs.primeFactors ∪
    (univ : Finset (I A B)).biUnion (fun i =>
      (univ : Finset (I A B)).biUnion (fun j => (cross (vec i) (vec j)).natAbs.primeFactors))

lemma excluded {z : ℤ} (hp : p.Prime) (hz : z ≠ 0) (hd : (p:ℤ) ∣ z) :
    p ∈ z.natAbs.primeFactors := by
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h
  exact Nat.mem_primeFactors.mpr ⟨hp,h,(Int.natAbs_pos.mpr hz).ne'⟩

lemma good (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime) (hu : p ∉ bad A B) :
    ¬(p:ℤ) ∣ 4*A^3+27*B^2 :=
  fun he => hu (mem_union_left _ (excluded hp hd he))

def residue (p : ℕ) (i : I A B) := tag A B p (vec i)

lemma residue_spec (hp : 0 < p) (i : I A B) :
    IsRoot A B p (residue p i) ∧ Span p (residue p i) (vec i) :=
  tag_spec (prim i) hp (by rw [zero]; simp)

lemma injective (hp : p.Prime) (hu : p ∉ bad A B) :
    Function.Injective (residue (A := A) (B := B) p) := by
  intro i j he
  by_contra hij
  obtain ⟨hr,hv⟩ := residue_spec hp.pos i
  have hw := (residue_spec hp.pos j).2
  rw [← he] at hw
  have hh := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans (span_cross hr hv hw)
  exact hu (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr
    ⟨j, mem_univ _, excluded hp (separated hij) hh⟩⟩))

end Branch

end BeyondBox.TwistCensus
