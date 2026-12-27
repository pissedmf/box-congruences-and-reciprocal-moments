module

public import BeyondBox.QuotientLift.Residues
public import BeyondBox.QuotientLift.Twisted
public import BeyondBox.QuotientLift.Units

/-!
# The explicit twisted polynomial over a stabilizer field
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField Icosahedron Polynomial WeightedDiagonal

namespace Problem

variable {G J I : Type*} [Group G] [Group J] [Finite I]

/-- A weighted triple in the actual stabilizer field. -/
structure Trial (P : Problem G J I) (u : P.Orbit) where
  D : P.K u
  U : P.K u
  V : P.K u

namespace Trial

variable {P : Problem G J I} {u : P.Orbit} (x : P.Trial u) (d : SignClass P.chart u)

def a : Qbar := P.embed u x.U / P.embed u x.D

def b : Qbar := P.embed u x.V / (P.embed u x.D)^3

def polynomial := twistPoly (d.α^2) x.a x.b

def value := twistR (d.α^2) (P.embed u x.D) (P.embed u x.U) (P.embed u x.V)

lemma a_mem : x.a ∈ P.chart.orbitField u :=
  (P.chart.orbitField u).div_mem (P.embed_mem u _) (P.embed_mem u _)

lemma b_mem : x.b ∈ P.chart.orbitField u :=
  (P.chart.orbitField u).div_mem (P.embed_mem u _)
    (_root_.pow_mem (P.embed_mem u x.D) (3:ℕ))

lemma branch_nonzero (hd : x.D ≠ 0) (hv : x.value d ≠ 0) :
    twistBranch (d.α^2) x.a x.b ≠ 0 := by
  have hD : P.embed u x.D ≠ 0 := (_root_.map_ne_zero (P.embed u)).mpr hd
  intro h
  apply hv
  rw [value, twistR_eq _ _ _ _ hD]
  exact mul_eq_zero_of_right _ h

variable {L : Arithmetic P.data.π P.q}
variable {k : ℕ} {B : ℝ → Finset (Point k)} {N : Point k → ℕ}
variable {S : SieveData B N} {t : Point k}

theorem admissible {T : Places P.chart L P.K}
    {z : 𝓞 (P.K u)} {c : Qbar} (hz : 0 < Ideal.absNorm (principal (P.K u) z))
    (he : P.embed u z = c * x.value d) (hd : x.D ≠ 0)
    (ht : T.Residues u (principal (P.K u) z) (x.polynomial d) S t) (hc₀ : S.Clean t) :
    T.admissible u (principal (P.K u) z) := by
  have hi : principal (P.K u) z ≠ 0 := by
    intro h
    apply hz.ne'
    rw [h]
    exact map_zero _
  have hv : x.value d ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    have h' : (z : P.K u) = 0 := (P.embed u).injective (he.trans (map_zero _).symm)
    have hz' : z = 0 := Subtype.ext h'
    exact hi (by simp [principal,hz'])
  obtain ⟨R,ρ,hc,ha,hs⟩ := d.root_action x.a_mem x.b_mem (x.branch_nonzero d hd hv)
  have hstable (s : ΓQ) (h : s ∈ P.chart.stabilizer u) : Stable (x.polynomial d) s := by
    intro y hy
    obtain ⟨i,rfl⟩ := (R.roots _).mp hy
    exact (R.roots _).mpr ⟨ρ ⟨s,h⟩ i,ha ⟨s,h⟩ i⟩
  exact ((ht.localData hstable).rootTests hi hc₀).admissible hi R ρ hc ha hs

end Trial
end Problem
end BeyondBox.QuotientLift
