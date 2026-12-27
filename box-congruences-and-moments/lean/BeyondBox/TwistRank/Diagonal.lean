module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A direct diagonalization of a two-dimensional lattice
-/

@[expose] public section

noncomputable section

open Int
open scoped Classical

namespace BeyondBox.TwistRank

private theorem least_positive {P : ℤ → Prop} {m : ℤ} (hm : 0 < m) (h : P m) :
    ∃ d : ℤ, 0 < d ∧ P d ∧ ∀ k, 0 < k → P k → d ≤ k := by
  have he : ∃ n : ℕ, 0 < (n : ℤ) ∧ P (n : ℤ) :=
    ⟨m.toNat, by simpa [Int.toNat_of_nonneg hm.le] using And.intro hm h⟩
  obtain ⟨hd, hd'⟩ := Nat.find_spec he
  refine ⟨_,hd,hd',?_⟩
  intro k hk h'
  have h₁ := Nat.find_min' he (m := k.toNat)
    (by simpa [Int.toNat_of_nonneg hk.le] using And.intro hk h')
  omega

private theorem multiple {P : ℤ → Prop} {d k : ℤ} (hd : 0 < d)
    (h : ∀ m, 0 < m → P m → d ≤ m) (hs : ∀ i, P (k - d*i)) : d ∣ k := by
  have hn := Int.emod_nonneg k hd.ne'
  have hl := Int.emod_lt_of_pos k hd
  apply Int.dvd_of_emod_eq_zero
  by_contra h'
  have he := hs (k / d)
  rw [← Int.emod_def] at he
  exact (h _ (by omega) he).not_gt hl

private theorem subtract_multiple {L : AddSubgroup (ℤ × ℤ)} {x y u v : ℤ}
    (h : (x,y) ∈ L) (h' : (u,v) ∈ L) (i : ℤ) : (x-i*u, y-i*v) ∈ L := by
  have h'' := L.sub_mem h (L.zsmul_mem h' i)
  change (x-i • u, y-i • v) ∈ L at h''
  simpa [zsmul_eq_mul] using h''

/-- The integral preimage contains both modulus directions. Choose a
least positive value of any integral linear form on any lattice vector.
It supplies the first coordinate of a unimodular change of basis. -/
theorem diagonal_lattice (L : AddSubgroup (ℤ × ℤ)) (M : ℤ) (hm : 0 < M)
    (hM : ∀ a b : ℤ, (a*M,b*M) ∈ L) :
    ∃ a b u v d e : ℤ, a*u+b*v = 1 ∧ 0 < d ∧ 0 < e ∧ d ∣ M ∧ e ∣ M ∧
      ∀ x y : ℤ, (x,y) ∈ L ↔ d ∣ a*x+b*y ∧ e ∣ u*y-v*x := by
  let P (k : ℤ) := ∃ x y a b : ℤ, (x,y) ∈ L ∧ a*x+b*y=k
  have hp : P M := ⟨_,_,1,0,hM 1 0,by ring⟩
  obtain ⟨d,hd,⟨x,y,a,b,hxy,hd'⟩,minD⟩ := least_positive hm hp
  have dc (i j : ℤ) : d ∣ i*x+j*y := by
    apply multiple hd minD
    intro k
    exact ⟨x,y,i-k*a,j-k*b,hxy,by rw [← hd']; ring⟩
  obtain ⟨u, hu⟩ := (show d ∣ x by simpa using dc 1 0)
  obtain ⟨v, hv⟩ := (show d ∣ y by simpa using dc 0 1)
  have hdet : a*u+b*v=1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [hu,hv] at hd'
    linarith
  have divD (p q : ℤ) (h : (p,q) ∈ L) : d ∣ a*p+b*q := by
    apply multiple hd minD
    intro k
    exact ⟨_,_,a,b,subtract_multiple h hxy k, by rw [← hd']; ring⟩
  let Q (t : ℤ) := (-b*t,a*t) ∈ L
  obtain ⟨e,he,he',minE⟩ := least_positive (P := Q) hm (hM (-b) a)
  have divE (t : ℤ) (ht : Q t) : e ∣ t := by
    apply multiple he minE
    intro i
    unfold Q
    rw [show -b*(t-e*i) = -b*t - i*(-b*e) by ring,
      show a*(t-e*i) = a*t - i*(a*e) by ring]
    exact subtract_multiple ht he' i
  have hdivM : d ∣ M := by
    simpa only [← mul_assoc,← add_mul,hdet,one_mul] using divD _ _ (hM u v)
  refine ⟨a,b,u,v,d,e,hdet,hd,he,hdivM,divE M (hM (-b) a),?_⟩
  intro p q
  constructor
  · intro h
    have hdq := divD p q h
    refine ⟨hdq,divE _ ?_⟩
    obtain ⟨i,hi⟩ := hdq
    have h₁ : -b * (u*q-v*p) = p-i*x := by
      rw [hu]
      linear_combination p*hdet - u*hi
    have h₂ : a * (u*q-v*p) = q-i*y := by
      rw [hv]
      linear_combination q*hdet - v*hi
    unfold Q
    rw [h₁,h₂]
    exact subtract_multiple h hxy i
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have h₁ : p = i*x-(-j)*(-b*e) := by
      rw [hu]
      linear_combination u*hi - b*hj - p*hdet
    have h₂ : q = i*y-(-j)*(a*e) := by
      rw [hv]
      linear_combination v*hi + a*hj - q*hdet
    have ht : (i*x,i*y) ∈ L := by
      have ht := L.zsmul_mem hxy i
      change (i • x,i • y) ∈ L at ht
      simpa [zsmul_eq_mul] using ht
    rw [h₁,h₂]
    exact subtract_multiple ht he' (-j)

end BeyondBox.TwistRank
