module

public import BeyondBox.SquareSieve.Consequences
public import BeyondBox.SquareSieve.Supply
public import BeyondBox.SquareAlgebra.Local
public import BeyondBox.Icosahedron.Recognition

/-!
# From the local cases to a full icosahedral representation
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra Function

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The external interpretation of the quintic. An even Galois action
is enough. Surjectivity and the exact ramification set are deduced below. -/
structure Specialization (d : Places Γ) (x : Triple) (ρ : Γ →* A5) : Prop where
  opened : IsOpen (ρ.ker : Set Γ)
  frobenius : SmallPattern x.1 x.2.1 x.2.2 →
    (∃ γ, orderOf (ρ γ) = 3) ∧ (∃ γ, orderOf (ρ γ) = 5)
  real : (∃ s : Finset ℝ, s.card = 5 ∧ ∀ z ∈ s,
    f ((x.2.1 : ℝ) / x.1) ((x.2.2 : ℝ) / (x.1 : ℝ) ^ 3) z = 0) →
    d.infinity ≤ ρ.ker
  good : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ x.1 → ¬ (p : ℤ) ∣ R x.1 x.2.1 x.2.2 →
    d.inertia p ≤ ρ.ker
  denominator : ∀ p : ℕ, p.Prime → 5 < p → (p : ℤ) ∣ x.1 →
    ¬ (p : ℤ) ∣ R x.1 x.2.1 x.2.2 → DenominatorSimple (x.2.1 : ZMod p) x.2.2 →
    d.inertia p ≤ ρ.ker
  branch : ∀ p : ℕ, p.Prime → 5 < p → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1 →
    Rv (x.1 : ZMod p) x.2.1 x.2.2 ≠ 0 → ∀ j : ℕ, 0 < j → j ≤ 2 →
    (p : ℤ) ^ j ∣ R x.1 x.2.1 x.2.2 → ¬ (p : ℤ) ^ (j + 1) ∣ R x.1 x.2.1 x.2.2 →
    ∃ σ : A5, orderOf σ = 2 ∧ (d.inertia p).map ρ = Subgroup.zpowers (σ ^ j)

def HasSpecializations (d : Places Γ) : Prop :=
  ∀ x : Triple, 0 < x.1 → 0 < -R x.1 x.2.1 x.2.2 →
    ∃ ρ : Γ →* A5, Specialization d x ρ

variable {d : Places Γ} {a n q : ℕ} {x : Triple} {ρ : Γ →* A5}

theorem Specialization.onto (s : Specialization d x ρ) (h : Admissible a n q x) :
    Surjective ρ := by
  have h2 := (h.units 2 Nat.prime_two (by decide)).1
  have h3 := (h.units 3 Nat.prime_three (by decide)).1
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := s.frobenius (small_pattern h.congr_u h.congr_v h2 h3)
  have hd (g : Γ) : orderOf (ρ g) ∣ Nat.card ρ.range := by
    let y : ρ.range := ⟨ρ g,g,rfl⟩
    have he : orderOf (ρ g) = orderOf y := orderOf_injective ρ.range.subtype Subtype.coe_injective y
    rw [he]
    exact orderOf_dvd_natCard y
  apply MonoidHom.range_eq_top.mp
  have h3' := hd u
  have h5' := hd v
  rw [hu] at h3'
  rw [hv] at h5'
  exact alternating_eq_top_of_dvd _ h3' h5'

theorem Specialization.profile (s : Specialization d x ρ) (h : Admissible a n q x) :
    Profile d n ρ := by
  have split (p : ℕ) (hp : p.Prime) : LocalCase x.1 x.2.1 x.2.2 n q p :=
    local_case hp (h.units p hp) (h.smooth p hp) h.exact_square
      h.squarefree h.q_squarefree h.coprime
  refine ⟨s.onto h,s.opened,s.real h.real,?_,?_⟩
  · intro p hp hn
    cases split p hp with
    | good hd hr => exact s.good p hp hd hr
    | infty h5 hd hr hsimple => exact s.denominator p hp h5 hd hr hsimple
    | once _ _ _ _ _ hd _ => exact (hn hd).elim
    | twice h5 hd hr hr' hs _ _ =>
      obtain ⟨σ,hσ,he⟩ := s.branch p hp h5 hd hs 2 (by decide) (by decide) hr hr'
      have hpow : σ ^ 2 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one _
      apply (Subgroup.map_eq_bot_iff _).mp
      rw [he,hpow,Subgroup.zpowers_one_eq_bot]
  · intro p hp hn
    have hR : (p : ℤ) ∣ R x.1 x.2.1 x.2.2 := by
      rw [← dvd_neg,h.exact_square]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hn) _
    cases split p hp with
    | good _ hr => exact (hr hR).elim
    | infty _ _ hr _ => exact (hr hR).elim
    | once h5 hd hr hr' hs _ _ =>
      obtain ⟨σ,hσ,he⟩ := s.branch p hp h5 hd hs 1 (by decide) (by decide) (by simpa using hr) hr'
      exact ⟨h5,σ,hσ,by simpa only [pow_one] using he⟩
    | twice _ _ _ _ _ hnot _ => exact (hnot hn).elim

theorem Realized.fields (h : Realized a n) (model : HasSpecializations d)
    (ht : TameFormula d) : RealizedFields d a n := by
  obtain ⟨q,x,hx⟩ := h
  have hn : 0 < n := by have := hx.nontrivial; omega
  have hq := Nat.pos_of_ne_zero hx.q_squarefree.ne_zero
  have hR : 0 < -R x.1 x.2.1 x.2.2 := by rw [hx.exact_square]; positivity
  obtain ⟨ρ,hs⟩ := model x hx.d_pos hR
  exact ⟨hx.nontrivial,hx.squarefree,hx.congr,(hs.profile hx).witness hx.squarefree ht⟩

theorem field_supply (pnt : PNT15) (ha : a = 1 ∨ a = 3)
    (setup : ∀ κ : ℝ, 3 / 2 < κ → κ < 25 / 16 → Nonempty (Setup a κ))
    (model : HasSpecializations d) (ht : TameFormula d) :
    Supply (RealizedFields d a) (fun n => n) (55 / 94) := by
  intro ε he
  obtain ⟨A,hA,hs⟩ := supply pnt ha setup ε he
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with Y hY
  obtain ⟨s,h,low⟩ := hY
  exact ⟨s,fun n hn => ⟨(h n hn).1.fields model ht,(h n hn).2⟩,low⟩

end BeyondBox.SquareSieve
