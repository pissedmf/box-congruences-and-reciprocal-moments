module

public import BeyondBox.CubicFourier.Physical
public import BeyondBox.SquareSieve.Count

/-!
# From a finite weighted sample of prescribed squares to the progression formula
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareSieve

variable {p q r m : ℕ}

def merge {a b : ℕ} (h : a.Coprime b) :
    ZMod (a ^ 2) × ZMod (b ^ 2) ≃+* ZMod ((a*b)^2) :=
  (ZMod.chineseRemainder ((h.pow_left 2).pow_right 2)).symm.trans
    (ZMod.ringEquivCongr (mul_pow a b 2).symm)

def tripleCRT (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) :
    Slots p q r ≃+* ZMod ((p*q*r)^2) :=
  ((merge hpq).prodCongr (RingEquiv.refl _)).trans (merge hpqr)

def embed (m : ℕ) (a : Triple) (z : Lattice × ℤ) : Triple :=
  (coset m a.1 z.1.1, coset m a.2.1 z.1.2, coset m a.2.2 z.2)

theorem embed_residue (m : ℕ) (a : Triple) (z : Lattice × ℤ) :
    residue m (embed m a z) = residue m a := by simp [residue, embed, coset]

theorem embed_injective (hm : 0 < m) (a : Triple) : Function.Injective (embed m a) := by
  have h : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  intro z t he
  simp only [embed, coset, Prod.mk.injEq, add_right_inj, mul_right_inj' h] at he
  exact Prod.ext (Prod.ext he.1 he.2.1) he.2.2

theorem embed_surj {a y : Triple} (h : residue m y = residue m a) :
    ∃ z, embed m a z = y := by
  have ex (s t : ℤ) (h : (s : ZMod m) = t) : ∃ u, coset m t u = s := by
    obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
    exact ⟨u, by rw [coset, ← hu, add_comm, sub_add_cancel]⟩
  simp only [residue, Prod.mk.injEq] at h
  obtain ⟨i,hi⟩ := ex _ _ h.1
  obtain ⟨j,hj⟩ := ex _ _ h.2.1
  obtain ⟨k,hk⟩ := ex _ _ h.2.2
  exact ⟨((i,j),k),Prod.ext hi (Prod.ext hj hk)⟩

def Matches (S : Samples) (W : Weight) (H : ℝ) (q : ℕ) : Prop :=
  ∀ t, W H t ≠ 0 → (t ∈ S H q ↔ Required q t.1 t.2.1 t.2.2)

/-- The only information about supports needed by the finite rearrangement.
Weights can vanish on arbitrarily many of the chosen index points. -/
structure Rectangle (W : Weight) (H : ℝ) (m : ℕ) (a : Triple) where
  D : Finset Lattice
  Y : Finset ℤ
  w : Lattice → ℂ
  g : ℤ → ℂ
  bound : ∀ x, ‖w x‖ ≤ 1
  support : ∀ z, W H (embed m a z) ≠ 0 → z ∈ D ×ˢ Y
  weight : ∀ z, (W H (embed m a z) : ℂ) = w z.1 * g z.2

variable {S : Samples} {W : Weight} {H : ℝ} {a : Triple}

namespace Rectangle

theorem row_eq (R : Rectangle W H m a) {Q : ℕ} (hm : 0 < m) (hs : Matches S W H Q) :
    (row S W H Q m (residue m a) : ℂ) =
    ∑ x ∈ R.D, R.w x * ∑ y ∈ R.Y with
      Required Q (coset m a.1 x.1) (coset m a.2.1 x.2) (coset m a.2.2 y), R.g y := by
  let ok (z : Lattice × ℤ) := Required Q (embed m a z).1 (embed m a z).2.1 (embed m a z).2.2
  let T := (R.D ×ˢ R.Y).filter ok
  have he : (∑ z ∈ T, R.w z.1 * R.g z.2) =
      (row S W H Q m (residue m a) : ℂ) := by
    unfold row
    rw [Complex.ofReal_sum]
    refine sum_bij_ne_zero (fun z _ _ => embed m a z) ?_ ?_ ?_ (fun z _ _ => (R.weight z).symm)
    · intro z hz hne
      have hn : W H (embed m a z) ≠ 0 := fun h => hne (by rw [← R.weight, h, Complex.ofReal_zero])
      exact mem_filter.mpr ⟨(hs _ hn).mpr (mem_filter.mp hz).2,embed_residue m a z⟩
    · exact fun _ _ _ _ _ _ e => embed_injective hm a e
    · intro t ht hn
      obtain ⟨ht,hr⟩ := mem_filter.mp ht
      obtain ⟨z,rfl⟩ := embed_surj hr
      have hn' : W H (embed m a z) ≠ 0 := fun h => hn (by rw [h, Complex.ofReal_zero])
      exact ⟨z,mem_filter.mpr ⟨R.support z hn',(hs _ hn').mp ht⟩,
        (R.weight z) ▸ hn,rfl⟩
  rw [← he]
  unfold T
  rw [sum_filter, sum_product]
  simp only [ok, embed, sum_filter, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have e (P : Prop) (a b : Decidable P) (u v : ℂ) :
      @ite ℂ P a u v = @ite ℂ P b u v := by rw [Subsingleton.elim a b]
  exact e _ _ _ _ _

variable [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

def grid (R : Rectangle W H m a) (p q r : ℕ) : Grid Lattice p q r :=
  progression p q r m a.1 a.2.1 R.D R.w R.bound

theorem physical_eq (R : Rectangle W H m a) (hm : 0 < m)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) (hs : Matches S W H (p*q*r)) :
    (R.grid p q r).physical (tripleCRT hpq hpqr) m a.2.2 R.Y R.g =
    (row S W H (p*q*r) m (residue m a) : ℂ) := by
  rw [Grid.physical, R.row_eq hm hs]

  refine sum_congr rfl fun x _ => congrArg (R.w x * ·) ?_
  refine sum_congr (Finset.ext (fun y => ?_)) (fun _ _ => rfl)
  rw [mem_filter, mem_filter]
  exact and_congr_right' (roots_crt _ hpq hpqr m a.1 a.2.1 a.2.2 R.D R.w R.bound x y)

/-- Concrete sample model. The CRT, progression support and original normalization
are deduced. The analytic hypotheses concern the individual weights and the cubic. -/
def model (R : Rectangle W H m a) (hm : 0 < m)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) (hs : Matches S W H (p*q*r))
    {κ l c M : ℝ} {hard : Bool} {d : ℕ}
    (ordinary : Grid.Ordinary (R.grid p q r) H m M)
    (square : hard = true → Grid.Hard (R.grid p q r) H m l M d)
    (P : PoissonLine ((p*q*r)^2) H m (p*q*r : ℕ) M)
    (hr : ‖P.main * (R.grid p q r).plain (H / m) - c‖ ≤ M / (H / m))
    (hmass : ∀ z, P.mass z =
      ((m : ℂ) * (((p*q*r : ℕ) : ℝ) : ℂ) ^ 2 / H ^ 3) *
      ∑ y ∈ R.Y with ((y : ℤ) : ZMod ((p*q*r)^2)) = z, R.g y) :
    Model hard Lattice p q r H (p*q*r : ℕ) m κ l c M
      (row S W H (p*q*r) m (residue m a)) d where
  grid := R.grid p q r
  origin := a.2.2
  crt := tripleCRT hpq hpqr
  ordinary := ordinary
  square := square
  line := P
  riemann := hr
  count := by
    rw [Grid.assemble_physical _ _ _ _ _ _ _ _ _ _ hmass, R.physical_eq hm hpq hpqr hs]
    push_cast
    rfl

end Rectangle

end BeyondBox.CubicFourier
