module

public import BeyondBox.MomentGeometry.Tensor
public import BeyondBox.MomentGeometry.Pruning
public import BoxMoments.Asymptotic.Generic

/-!
# Selection away from a specified exceptional polynomial
-/

@[expose] public section

noncomputable section

section

open Finset Function
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ : Type} [Fintype κ] {p ℓ U R : ℕ} [Fact ℓ.Prime]

def interval (U : ℕ) (u : ZMod ℓ) := 1 ≤ u.val ∧ u.val ≤ U

/-- Input before any probabilistic deletion or choice of congruence.
The polynomial W combines the finite list of exceptional conditions.
Independence on the full support supplies a nonzero evaluation before
we restrict to a sampled product. -/
structure Trial (κ : Type) [Fintype κ] (p ℓ U R : ℕ) [Fact ℓ.Prime] where
  X : Type
  I : Type
  J : Type
  [sites : Fintype X]
  [rows : Fintype I]
  [features : Fintype J]
  [decX : DecidableEq X]
  [decI : DecidableEq I]
  [decJ : DecidableEq J]
  x : X → κ → ℤ
  indexed : Function.Injective x
  v : X → I → ℝ
  c : ZMod ℓ → J → ℝ
  η : ℝ
  M : ℝ
  π : ℝ
  deletions : ℕ
  column_bounds : Features c π M
  rejected : ∀ u, ¬interval U u → ∀ j, c u j = 0
  period : π = (U:ℝ) / ℓ
  pos : 0 < π
  nonneg : 0 ≤ M
  W : (Fin R → X × ℤ) → (Option κ → ℤ) → ℝ
  proper : ∃ y b, W y b ≠ 0
  coeff : ∀ y b i, ∃ f : Polynomial ℝ, f.natDegree < p ∧
    ∀ z, W y (update b i z) = f.eval (z:ℝ)
  basis : ∀ (S : Finset X) (T : Matrix I I ℝ), White v S T →
    ∃ φ : X × ℤ → I × J → ℝ,
      (∀ x ∈ S, ∀ u : ZMod ℓ, interval U u →
        ∀ q, φ (x,u.val) q = column v T x q.1 * c u q.2) ∧
      ∀ y b i, ∃ w : I × J → ℝ, ∀ z,
        W (update y i z) b = ∑ q, w q * φ z q

attribute [instance] Trial.sites Trial.rows Trial.features Trial.decX Trial.decI Trial.decJ

structure Trial.Valid (A : Trial κ p ℓ U R) : Prop where
  separated : Function.Injective (fun i j => (A.x i j : ZMod ℓ))
  resistant : Resilience A.v A.η A.deletions
  small : (Fintype.card (A.I × A.J):ℝ)^2 * (A.η*A.M) < A.π

/-- All ingredients of the avoidance predicate are explicit, including
the common lift, the coefficient bounds and the same auxiliary prime
for every selected site. -/
def Successful (A : Trial κ p ℓ U R) (y : Fin R → A.X × ℤ) (b : Option κ → ℤ) :=
  A.W y b ≠ 0 ∧ (∀ j, 0 ≤ b j ∧ b j < (ℓ:ℤ)*p) ∧
  ∀ i, 1 ≤ (y i).2 ∧ (y i).2 ≤ U ∧ (value b (A.x (y i).1) : ZMod ℓ) = (y i).2

theorem Trial.choose (A : Trial κ p ℓ U R) (H : A.Valid) : ∃ y b, Successful A y b := by
  obtain ⟨S,T,hT,hh⟩ := prune H.resistant
  let s := fun i : S => fun j => (A.x i.val j : ZMod ℓ)
  have hs : Function.Injective s := H.separated.comp Subtype.val_injective
  obtain ⟨a,ha⟩ := select s hs hh A.column_bounds A.pos A.nonneg H.small
  obtain ⟨φ,hφ,hW⟩ := A.basis S T hT
  let P : Chart S A.I A.J κ (A.X × ℤ) ℓ s A.c
      (fun x => column A.v T x.val) := {
    keep := interval U
    atPoint := fun x u => (x.val,u.val)
    φ := φ
    values := fun x => hφ _ x.property
    zero := A.rejected }
  have hc : ∃ y : Fin R → A.X × ℤ, (∀ i, P.Hits a (y i)) ∧ ∃ b, Lifts a p b ∧ A.W y b ≠ 0 := by
    by_contra! hn
    obtain ⟨y,b,hb⟩ := A.proper
    refine hb (P.product ha (fun z => A.W z b) (fun z i => hW z b i) ?_ y)
    intro z hz
    exact grid a (A.W z) (A.coeff z) (hn z hz) b
  obtain ⟨y,hy,b,hb,hn⟩ := hc
  refine ⟨y,b,hn,bounds hb,fun i => ?_⟩
  obtain ⟨x,hx,he⟩ := hy i
  change interval U (affine (s x) a) at hx
  rw [he]
  simp only [P]
  exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2,
    by rw [congruence hb]; simp [s]⟩

end BeyondBox.MomentGeometry.Selection

end

/-!
## The sampling margin pays for pruning and concentration
-/

section

open Finset Filter BoxMoments.Asymptotic
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ : Type} [Fintype κ] {p ℓ U₀ R : ℕ} [Fact ℓ.Prime]
  {σ q q' D L : ℝ}

/-- A filtered basis on the support can be supplied before leverage
pruning. Its columns have integral values. The robust independence here
is required only after deleting at most the indicated number of points. -/
structure Prepared (A : Trial κ p ℓ U₀ R) (τ q q' D L : ℝ) : Prop where
  integral : ∀ x i, ∃ n : ℤ, A.v x i = n
  thin : ∀ S : Finset A.X, ¬LinearIndependent ℝ (evaluations A.v S) →
    (S.card : ℝ) ≤ L * (p:ℝ)^τ
  height : score A.v univ ≤ (p:ℝ)^D
  bound : (Fintype.card (A.I × A.J):ℝ)^2 * A.M ≤ L
  leverage : A.η = (p:ℝ)^(-q)
  room : A.deletions = ⌈(p:ℝ)^q'⌉₊

theorem decay {x η : ℝ} {n : ℕ} (hx : 0 < x) (hη : η ≤ 1)
    (hn : D * Real.log x < (n:ℝ)*η) :
    (1-η)^n * x^D < 1 := by
  have he : 1-η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hη) he n)
    (Real.rpow_nonneg hx.le D)).trans_lt ?_
  rw [← Real.exp_natCast_mul,Real.rpow_def_of_pos hx,← Real.exp_add,Real.exp_lt_one_iff]
  linarith

theorem log_small (S : Scale) (hqq : q < q') (D : ℝ) :
    ∀ᶠ i in U, D * Real.log (S.N i) < (S.N i:ℝ)^(q'-q) := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hqq)).tendsto_div_nhds_zero
  have hl : Tendsto (fun i => (S.N i:ℝ)) (U : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr S.eventually)
  have ht := (h.const_mul D).comp hl
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with i hi
  change D * (Real.log (S.N i) / (S.N i:ℝ)^(q'-q)) < 1 at hi
  rw [← mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos (S.pos i) _)] at hi
  exact hi

/-- The probability cutoff and deletion budget work simultaneously
for every sufficiently large member of the chosen scale. -/
theorem calibrate (S : Scale) {τ β : ℝ} (hσ : 0 < σ) (ht : σ ≤ τ)
    (hq : τ < q) (hqq : q < q') (hb : q' < τ+β) (D L : ℝ) :
    ∀ᶠ i in U, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : ℕ) (A : Trial κ (S.N i) ℓ u R),
      Prepared A τ q q' D L →
      (S.N i : ℝ)^(τ+β) ≤ 4 * Fintype.card A.X →
      (S.N i : ℝ)^(-σ) / 2 ≤ A.π →
      Function.Injective (fun x j => (A.x x j : ZMod ℓ)) → A.Valid := by
  have hs' := ht.trans_lt hq
  filter_upwards [log_small S hqq D,S.compare (neg_lt_neg hs') (2*L),
    S.compare ((hq.trans hqq).trans hb) (8*L),S.compare hb 16] with i hs hl hm hn
  intro ℓ _ u A H hX hπ hin
  have h₁ : 1 ≤ (S.N i : ℝ) := Nat.one_le_cast.mpr (by have := S.large i; omega)
  have h₂ := S.pos i
  have he : A.η ≤ 1 := by
    rw [H.leverage]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (show -q ≤ 0 by linarith)).trans_eq
      (Real.rpow_zero _)
  have hi (T : Finset A.X) (hT : Fintype.card A.X ≤ T.card + A.deletions) :
      LinearIndependent ℝ (evaluations A.v T) := by
    by_contra hf
    have hthin := H.thin T hf
    have hu := Real.one_le_rpow h₁ (show 0 ≤ q' by linarith)
    have hd := Nat.ceil_lt_add_one (zero_le_one.trans hu)
    rw [H.room] at hT
    have hc := (Nat.cast_le (α := ℝ)).mpr hT
    rw [Nat.cast_add] at hc
    linarith only [hc,hd,hu,hthin,hm,hn,hX]
  refine ⟨hin,⟨he,fun T ht => rank_bound H.integral (hi T ht),?_⟩,?_⟩
  · refine (mul_le_mul_of_nonneg_left H.height (pow_nonneg (sub_nonneg.mpr he) _)).trans_lt
      (decay h₂ he ?_)
    rw [H.room,H.leverage]
    have hx := mul_le_mul_of_nonneg_right (Nat.le_ceil ((S.N i:ℝ)^q'))
      (Real.rpow_nonneg h₂.le (-q))
    rw [← Real.rpow_add h₂,← sub_eq_add_neg] at hx
    exact hs.trans_le hx
  have h := mul_le_mul_of_nonneg_right H.bound (Real.rpow_nonneg h₂.le (-q))
  rw [H.leverage]
  exact lt_of_lt_of_le (by linarith only [h,hl]) hπ

end BeyondBox.MomentGeometry.Selection

end
