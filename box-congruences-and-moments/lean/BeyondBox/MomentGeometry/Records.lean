module

public import BeyondBox.MomentGeometry.Trial
public import BoxMoments.Geometry.Entries
public import BoxMoments.Support.Primes

/-!
# Arithmetical records supplied by the selected samples
-/

@[expose] public section

noncomputable section

section

open Finset Function Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ : Type} [Fintype κ] {p ℓ U R : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- An actual integral tuple on the graph modulo the auxiliary prime. -/
structure Record (κ : Type) [Fintype κ] (R : ℕ) where
  p : ℕ
  ℓ : ℕ
  [prime : Fact p.Prime]
  [aux : Fact ℓ.Prime]
  U : ℕ
  positive : 0 < U
  x : Fin R → κ → ℤ
  u : Fin R → ℤ
  a : Option κ → ℤ
  coeff : ∀ j, 0 ≤ a j ∧ a j < (ℓ:ℤ)*p
  interval : ∀ i, 1 ≤ u i ∧ u i ≤ U
  congruent : ∀ i, (value a (x i) : ZMod ℓ) = u i

attribute [instance] Record.prime Record.aux

def Trial.record (A : Trial κ p ℓ U R) {y : Fin R → A.X × ℤ} {b : Option κ → ℤ}
    (h : Successful A y b) : Record κ R where
  p := p
  ℓ := ℓ
  U := U
  positive := by
    by_contra! hz
    have ha := A.pos
    rw [A.period,Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_div] at ha
    exact ha.false
  x := fun i => A.x (y i).1
  u := fun i => (y i).2
  a := b
  coeff := h.2.1
  interval := fun i => ⟨(h.2.2 i).1,(h.2.2 i).2.1⟩
  congruent := fun i => (h.2.2 i).2.2

theorem Record.cost (P : Record κ R) :
    (∑ i, hInt (P.u i)) + ∑ j, hInt (P.a j) ≤
    R * Real.log P.U + Fintype.card (Option κ) *
      (Real.log P.p + Real.log P.ℓ) := by
  have hp := P.prime.out.pos
  have hℓ := P.aux.out.pos
  have hu (i) : hInt (P.u i) ≤ Real.log P.U := by
    have h := P.interval i
    simpa using hInt_bound (b := 1) P.positive (show (P.u i).natAbs ≤ P.U ^ 1 by
      rw [pow_one]; omega)
  have ha (j) : hInt (P.a j) ≤ Real.log P.p + Real.log P.ℓ := by
    have h := P.coeff j
    have hh : (P.a j).natAbs ≤ (P.ℓ*P.p)^1 := by
      rw [pow_one,← Int.ofNat_le,Int.natCast_natAbs,abs_of_nonneg h.1,Int.natCast_mul]
      exact h.2.le
    simpa only [Nat.cast_one,one_mul,Nat.cast_mul,Real.log_mul (by positivity : (P.ℓ:ℝ) ≠ 0)
      (by positivity : (P.p:ℝ) ≠ 0),add_comm] using hInt_bound (Nat.mul_pos hℓ hp) hh
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    add_le_add (sum_le_sum (s := univ) (fun i _ => hu i))
      (sum_le_sum (s := univ) (fun j _ => ha j))

end BeyondBox.MomentGeometry.Selection

end

/-!
## Selecting a prime and then a common residue form
-/

section

open Finset Filter BoxMoments BoxMoments.Asymptotic
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ : Type} [Fintype κ] {p ℓ B R : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {σ τ q q' D L : ℝ}

def allotment (p ℓ : ℕ) (σ : ℝ) := ⌊(ℓ:ℝ) * (p:ℝ)^(-σ)⌋₊

omit [Fact p.Prime] in
theorem share (h : 2 ≤ (ℓ:ℝ) * (p:ℝ)^(-σ)) :
    (p:ℝ)^(-σ) / 2 ≤ (allotment p ℓ σ:ℝ) / ℓ := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos ℓ))]
  unfold allotment
  linarith [Nat.lt_floor_add_one ((ℓ:ℝ)*(p:ℝ)^(-σ))]

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem ample (h : (p:ℝ)^σ * 2 < (p:ℝ)^B) (hl : p^B < ℓ)
    (hp : 0 < p) : 2 ≤ (ℓ:ℝ) * (p:ℝ)^(-σ) := by
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (h.trans (by exact_mod_cast hl)).le

omit [Fact p.Prime] [Fintype κ] in
theorem separated {X : Type} (x : X → κ → ℤ) (hx : Function.Injective x)
    (hm : ∀ a i, 0 ≤ x a i ∧ x a i < (p:ℤ)) (hp : p < ℓ) :
    Function.Injective (fun a i => (x a i : ZMod ℓ)) := by
  have h (u i) : (((x u i : ZMod ℓ).val:ℕ):ℤ) = x u i :=
    (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (hm u i).1
      ((hm u i).2.trans (by exact_mod_cast hp)))
  intro a b he
  exact hx (funext fun i => (h a i).symm.trans
    ((congrArg (fun z : ZMod ℓ => (z.val:ℤ)) (congrFun he i)).trans (h b i)))

/-- A chart on a dense subfamily before the prime or form is chosen.
The exceptional polynomial can depend on the required open W. -/
def OpenData (p : ℕ) [Fact p.Prime] (T : Finset (κ → ℤ)) (B e : ℕ)
    (σ τ q q' D L : ℝ) (W : Record κ R → Prop) :=
  ∃ (E : Finset (κ → ℤ)) (chart : (κ → ℤ) → ℕ),
    E ⊆ T ∧ T.card ≤ 2 * E.card ∧
    (∀ x ∈ E, 0 < chart x ∧ chart x ≤ (p^B)^e) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], p^B < ℓ → ℓ ≤ 2^(2*e+1) * p^B →
      ∀ Y ⊆ E, E.card ≤ 2 * Y.card → (∀ x ∈ Y, ¬ ℓ ∣ chart x) →
        ∃ A : Trial κ p ℓ (allotment p ℓ σ) R,
          Prepared A τ q q' D L ∧ Set.range A.x = ↑Y ∧
            ∀ y b (h : Successful A y b), W (A.record h)

theorem OpenData.hit {T : Finset (κ → ℤ)} {e : ℕ} {W : Record κ R → Prop}
    (H : OpenData p T B e σ τ q q' D L W)
    (hB : 1 ≤ B) (h : (p:ℝ)^σ * 2 < (p:ℝ)^B)
    (hm : ∀ x ∈ T, ∀ j, 0 ≤ x j ∧ x j < (p:ℤ))
    {β : ℝ} (ht : (p:ℝ)^(τ+β) ≤ T.card)
    (hc : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : ℕ) (A : Trial κ p ℓ u R),
      Prepared A τ q q' D L → (p:ℝ)^(τ+β) ≤ 4 * Fintype.card A.X →
      (p:ℝ)^(-σ) / 2 ≤ A.π → Function.Injective (fun x j => (A.x x j : ZMod ℓ)) →
        A.Valid) :
    ∃ z : Record κ R, (∀ j, z.x j ∈ T) ∧ W z := by
  obtain ⟨E,f,he,het,hf,hA⟩ := H
  have hp := (Fact.out : p.Prime)
  have hh : p ≤ p^B := by simpa using pow_le_pow_right₀ hp.pos hB
  obtain ⟨ℓ,hl,hlo,hhi,hY⟩ := Support.good_prime E f (hp.one_lt.trans_le hh) hf
  let : Fact ℓ.Prime := ⟨hl⟩
  let Y := E.filter fun x => ¬ ℓ ∣ f x
  obtain ⟨A,hprep,hs,hw⟩ := hA ℓ hlo hhi Y (filter_subset _ _) hY
    (fun _ hx => (mem_filter.mp hx).2)
  have hy (x) : A.x x ∈ T := by
    have hh' : A.x x ∈ Y := show A.x x ∈ (Y : Set _) from hs ▸ Set.mem_range_self x
    exact he (mem_filter.mp hh').1
  have hcard : T.card ≤ 4 * Fintype.card A.X := by
    have hu : Y = univ.image A.x := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,hs]
    have hu' : Y.card = Fintype.card A.X := by rw [hu,card_image_of_injective _ A.indexed,card_univ]
    change E.card ≤ 2 * Y.card at hY
    omega
  have hi := separated A.x A.indexed (fun x => hm _ (hy x)) (hh.trans_lt hlo)
  have hv := hc ℓ _ A hprep (ht.trans (by exact_mod_cast hcard))
    (by rw [A.period]; exact share (ample h hlo hp.pos)) hi
  obtain ⟨y,b,hb⟩ := A.choose hv
  exact ⟨A.record hb,fun j => hy (y j).1,hw y b hb⟩

end BeyondBox.MomentGeometry.Selection

end
