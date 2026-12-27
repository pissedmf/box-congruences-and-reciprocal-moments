module

public import BeyondBox.SquareSieve.Fields
public import BeyondBox.SquareSieve.Scale

/-!
# The regular, quintic and quadratic lower bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- All data visible on the two finite quotients and the point stabilizer. -/
def FieldWitness (d : Places Γ) (n : ℕ) : Prop :=
  ∃ ρ : Γ →* A5, Profile d n ρ ∧
    ρ.ker.index = 60 ∧ (quintic ρ).index = 5 ∧ (quintic ρ).normalCore = ρ.ker ∧
    d.disc ρ.ker = n ^ 30 ∧ d.disc (quintic ρ) = n ^ 2

def RegularField (d : Places Γ) (E : Subgroup Γ) : Prop :=
  ∃ ρ : Γ →* A5, Surjective ρ ∧ IsOpen (ρ.ker : Set Γ) ∧ d.infinity ≤ ρ.ker ∧ E = ρ.ker

def QuinticDiscriminant (d : Places Γ) (D : ℕ) : Prop :=
  ∃ ρ : Γ →* A5, Surjective ρ ∧ IsOpen (ρ.ker : Set Γ) ∧ d.infinity ≤ ρ.ker ∧
    (quintic ρ).index = 5 ∧ (quintic ρ).normalCore = ρ.ker ∧ D = d.disc (quintic ρ)

/-- The kernel of the quadratic character is the subgroup representing
the quadratic base. The two inclusions express trivial relative inertia. -/
def QuadraticField (d : Places Γ) (a : ℕ) (K : Subgroup Γ) : Prop :=
  K.index = 2 ∧ IsOpen (K : Set Γ) ∧ (d.infinity ≤ K ↔ a = 1) ∧
    ∃ (χ : Γ →* C2) (ρ : Γ →* A5), K = χ.ker ∧ IsOpen (ρ.ker : Set Γ) ∧ Surjective (ρ.prod χ) ∧
      Surjective (ρ.comp K.subtype) ∧ d.infinity ⊓ K ≤ ρ.ker ∧
      ∀ p : ℕ, p.Prime → d.inertia p ⊓ K ≤ ρ.ker

variable {d : Places Γ} {a n : ℕ} {ρ : Γ →* A5}

theorem Profile.witness (h : Profile d n ρ) (hs : Squarefree n) (ht : TameFormula d) :
    FieldWitness d n :=
  ⟨ρ,h,(onto_index h.onto).trans order_A5,quintic_index h.onto,
    quintic_core h.onto,h.discriminants hs ht⟩

theorem Profile.quadratic (h : Profile d n ρ) (ha : a = 1 ∨ a = 3)
    (hn : 1 < n) (hc : n % 4 = a) (hs : Squarefree n)
    (hq : QuadraticTheory d) (ht : TamePair d) :
    ∃ K, QuadraticField d a K ∧ d.disc K = n := by
  obtain ⟨hs',he,hm,hsgn⟩ := signed_properties ha hn hc hs
  obtain ⟨χ,hχ,hopen,hD,hi,hr⟩ := hq (signed a n) hs' (by rwa [he]) hm
  have hpair := pair_onto h.onto hχ
  refine ⟨χ.ker,⟨(onto_index hχ).trans binary_card,hopen,hi.trans hsgn,χ,ρ,rfl,h.opened,
    hpair,onto_relative hpair,inf_le_left.trans h.real,?_⟩,hD.trans he⟩
  intro p hp
  by_cases hd : p ∣ n
  · apply FieldProducts.tame_pair _ _ _ (ht ρ χ p h.opened hopen hp (h.ramified p hp hd).1)
      (fun g _ => binary_square (χ g)) _ (hr p hp (by rwa [he]))
    intro g hg
    let x : (d.inertia p).map ρ := ⟨ρ g,g,hg,rfl⟩
    have hx : x ^ 2 = 1 := by rw [← h.inertia_card hp hd]; exact pow_card_eq_one'
    exact congrArg Subtype.val hx
  · exact inf_le_left.trans (h.off p hp hd)

def RealizedFields (d : Places Γ) (a n : ℕ) : Prop :=
  1 < n ∧ Squarefree n ∧ n % 4 = a ∧ FieldWitness d n

theorem corollaries (hs : Supply (RealizedFields d a) (fun n => n) (55 / 94))
    (ha : a = 1 ∨ a = 3) (hq : QuadraticTheory d) (ht : TamePair d) :
    Supply (RegularField d) (fun E => (d.disc E : ℝ)) (11 / 564) ∧
    Supply (QuinticDiscriminant d) (fun D => D) (55 / 188) ∧
    Supply (QuadraticField d a) (fun K => (d.disc K : ℝ)) (55 / 94) := by
  constructor
  · rw [show (11 : ℝ) / 564 = (55 / 94) / (↑(30 : ℕ) : ℝ) by norm_num]
    refine hs.power (e := 30) (by decide) ?_
    rintro n ⟨_,_,_,ρ,h,_,_,_,hD,_⟩
    exact ⟨ρ.ker,⟨ρ,h.onto,h.opened,h.real,rfl⟩,by rw [hD, Nat.cast_pow]⟩
  constructor
  · rw [show (55 : ℝ) / 188 = (55 / 94) / (↑(2 : ℕ) : ℝ) by norm_num]
    refine hs.power (e := 2) (by decide) ?_
    rintro n ⟨_,_,_,ρ,h,_,hi,hcore,_,hD⟩
    exact ⟨d.disc (quintic ρ),⟨ρ,h.onto,h.opened,h.real,hi,hcore,rfl⟩,by rw [hD, Nat.cast_pow]⟩
  · rw [show (55 : ℝ) / 94 = (55 / 94) / (↑(1 : ℕ) : ℝ) by norm_num]
    refine hs.power (e := 1) (by decide) ?_
    rintro n ⟨hn,hns,hc,ρ,h,_⟩
    obtain ⟨K,hK,he⟩ := h.quadratic ha hn hc hns hq ht
    exact ⟨K,hK,by rw [he, pow_one]⟩

end BeyondBox.SquareSieve
