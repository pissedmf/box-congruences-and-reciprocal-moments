module

public import BeyondBox.SignedTest.End
public import BeyondBox.SignedTest.Escape

/-!
# Signed and absolute primitive averages over the actual nearby families
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment Filter

/-- A finite-sum form of the uniform average. The abundance theorem gives
positive cardinality in the tested range. -/
def Test (bound : ℤ → ℝ → ℝ) : Prop :=
  ∀ (b C ε c : ℝ), Parameters b C ε c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) → Hard N K q (radius N b) →
      let G := testSet (radius N b) c N K q a σ
      bound σ (∑ p ∈ G, primitiveValue ε M N K q a σ p) ≤ e * G.card

def SignedTests : Prop := Test (fun σ x => (σ:ℝ)*x)
def TwoSidedTests : Prop := Test (fun _ x => |x|)

/-- Nonemptiness is the only consequence of the nearby sieve required
for the descent. -/
def Populated : Prop :=
  ∀ (b C ε c : ℝ), Parameters b C ε c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) → Hard N K q (radius N b) →
      (testSet (radius N b) c N K q a σ).Nonempty

theorem TwoSidedTests.signed (hs : TwoSidedTests) : SignedTests := by
  intro b C ε c hp σ hσ e he
  filter_upwards [hs b C ε c hp σ hσ e he] with N h
  intro M K q a hd hx
  apply le_trans _ (h M K q a hd hx)
  rcases hσ with rfl|rfl
  · simp only [Int.cast_one,one_mul,le_abs_self]
  · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_le_abs]

/-- The forward implication gives uniform control even before taking averages. -/
def Pointwise : Prop :=
  ∀ (b C ε c : ℝ), Parameters b C ε c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) →
      ∀ p ∈ testSet (radius N b) c N K q a σ, |primitiveValue ε M N K q a σ p| ≤ e

theorem truelsen_pointwise (hm : MobBound) (ht : Truelsen) :
    Pointwise := by
  intro b C ε c hp σ hσ e he
  have hb := hp.bpos
  obtain ⟨k,hk⟩ := choose_steps hb
  have hδ : 0 < e/2 / (2:ℝ)^k := by positivity
  have hb' : 0 < b/2 := by positivity
  have hT := ht C (b/2) (10*b) _ hp.aspect hb' (by positivity) hδ
  filter_upwards [hp.eventual,eventually_small hb (show 0 < e/2 by positivity),hT,
    hm C (b/2) hp.aspect hb'] with N hR he' ht' hm'
  intro M K q a hd
  let G := testSet (radius N b) c N K q a σ
  have hr : 0 < radius N b := by linarith [hR.radius]
  have hN : 0 < (N:ℝ) := hr.trans_le hR.size
  have hpoint (p) (hp' : p ∈ G) : |primitiveValue ε M N K q a σ p| ≤ e := by
    obtain ⟨hQ,hQ'⟩ := den_range (show 0 ≤ outer N (radius N b) by unfold outer; positivity) (mem_family.mp hp').1
    obtain ⟨hdv,hmo⟩ := hd.compare hk hp hR hm' hσ hp'
    have hA := test_coprime hp' hσ
    have hmod : (den p:ℝ) ≤ (N:ℝ)^(2-b/2) := by
      rw [Real.rpow_sub hN,Real.rpow_two,le_div_iff₀ (show 0 < (N:ℝ)^(b/2) from hr)]
      exact lift_modulus hR hQ'
    have hl : (N:ℝ)^(10*b) ≤ target σ ε K q (den p) := by
      have hh := hd.length.trans (Nat.cast_le.mpr (hd.target_grows hp hR hσ hQ))
      rw [scale_power,show b/2*(20:ℕ) = 10*b by push_cast; ring] at hh
      exact hh
    have hc (f) (hf : f ∈ (den p).divisors) :
        |E f (num q a σ p) M N (target σ ε K q (den p))| ≤ e/2 / (2:ℝ)^k := by
      obtain ⟨hfd,hne⟩ := Nat.mem_divisors.mp hf
      have hQp := Nat.pos_of_ne_zero hne
      exact ht' _ _ _ _ hd.lo hd.hi
        ((Nat.cast_le.mpr (Nat.le_of_dvd hQp hfd)).trans hmod) hl
        (Nat.pos_of_dvd_of_pos hfd hQp)
        (hA.of_isCoprime_of_dvd_right (by exact_mod_cast hfd))
    apply (mob_upper hδ.le hdv hc hmo).trans
    rw [mul_div_cancel₀ _ (show (2:ℝ)^k ≠ 0 by positivity)]
    linarith
  exact hpoint

theorem Pointwise.two_sided (h : Pointwise) : TwoSidedTests := by
  intro b C ε c hp σ hσ e he
  filter_upwards [h b C ε c hp σ hσ e he] with N hN
  intro M K q a hd _
  have hpoint := hN M K q a hd
  let G := testSet (radius N b) c N K q a σ
  change |∑ p ∈ G, primitiveValue ε M N K q a σ p| ≤ e * G.card
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum hpoint).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm]))

theorem truelsen_two_sided (hm : MobBound) (ht : Truelsen) :
    TwoSidedTests := (truelsen_pointwise hm ht).two_sided

def Stage (b C : ℝ) (n : ℕ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
    Scale N M K q a C (radius N b) → (q:ℝ) ≤ K*radius N b^n → |E q a M N K| ≤ e

private theorem exclude_hard (hm : MobBound) (hS : Populated) (ht : SignedTests)
    {b C ε c L : ℝ} {n : ℕ} (hp : Parameters b C ε c) (hε : ε < L/10)
    (hL : L ≤ 1) (ih : Stage b C n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) → Hard N K q (radius N b) →
      (q:ℝ) ≤ K*radius N b^(n+1) → (σ:ℝ) * E q a M N K < L := by
  have hb := hp.bpos
  have hL' : 0 < L := by linarith [hp.epos]
  obtain ⟨k,hk⟩ := choose_steps hb
  have hδ : 0 < L/4 / (2:ℝ)^k := by positivity
  have he : 0 < L/8 := by positivity
  filter_upwards [hp.eventual,eventually_small hb (show 0 < L/16 by positivity),
      hm C (b/2) hp.aspect (by positivity),hS b C ε c hp σ hσ,
      ht b C ε c hp σ hσ _ he, ih _ hδ] with N hR hsmall hmob hpop htest hproper
  intro M K q a hd hx hbudget
  by_contra! hbad
  obtain ⟨p,_,f,_,_,hbad',hd',hb'⟩ := proper_failure hk hd hp hR hmob hσ hε hL hsmall hbad
    hbudget (hpop M K q a hd hx) (htest M K q a hd hx)
  exact hbad'.not_ge (hproper _ _ _ _ hd' hb')

theorem all_stages (hE : EndBound) (hm : MobBound) (hS : Populated) (ht : SignedTests)
    {b C : ℝ} (hb : 0 < b) (hb' : b < 1/20) (hC : 1 ≤ C) (n : ℕ) :
    Stage b C n := by
  induction n with
  | zero =>
    intro e he
    filter_upwards [end_of_small_ratio hE hC hb he,
      eventually_ge_atTop (1:ℕ)] with N h hN
    intro M K q a hd hbudget
    simp only [pow_zero,mul_one] at hbudget
    apply h M K q a hd
    have ht : radius N b ≤ N := by
      simpa [radius] using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ N by exact_mod_cast hN) (show b/2 ≤ 1 by linarith)
    exact not_lt_of_ge (mul_le_mul hbudget ht (by unfold radius; positivity) (by positivity))
  | succ n ih =>
    intro e he
    let L := min 1 e
    let ε := L/20
    let c := ε/(4*C)
    have hL : 0 < L := lt_min zero_lt_one he
    have hL' : L ≤ 1 := min_le_left _ _
    have hL'' : L ≤ e := min_le_right _ _
    have hC' : 0 < C := by linarith
    have hε : 0 < ε := by unfold ε; positivity
    have hε' : ε < L/10 := by unfold ε; linarith
    have hp : Parameters b C ε c :=
      ⟨hb,hb',hC,hε,by linarith,by unfold c; positivity,
        div_lt_div_of_pos_left hε (by positivity) (by linarith)⟩
    filter_upwards [end_of_small_ratio hE hC hb he,
      exclude_hard hm hS ht hp hε' hL' ih 1 (Or.inl rfl),
      exclude_hard hm hS ht hp hε' hL' ih (-1) (Or.inr rfl)] with N hend hplus hminus
    intro M K q a hd hbudget
    by_cases hx : Hard N K q (radius N b)
    · have h₁ := hplus M K q a hd hx hbudget
      have h₂ := hminus M K q a hd hx hbudget
      push_cast at h₁ h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact hend M K q a hd hx

theorem signed_truelsen (hE : EndBound) (hm : MobBound) (hS : Populated)
    (ht : SignedTests) : Truelsen := by
  intro C δ η e hC hδ hη he
  let b := min (1/40) (min (δ/20) (η/20))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1/20 := (min_le_left _ _).trans_lt (by norm_num)
  have hbd : b ≤ δ/20 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hbe : b ≤ η/20 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨n,hn⟩ := choose_steps hb
  filter_upwards [all_stages hE hm hS ht hb hb' hC n e he,
    eventually_gt_atTop (1:ℕ),radius_large hb 1] with N h hN hr
  intro M K q a hlo hhi hm' hk hq ha
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hd : Scale N M K q a C (radius N b) := by
    refine ⟨hlo,hhi,?_,?_,hq,ha⟩
    · have h' := Real.rpow_le_rpow_of_exponent_le hN'.le (show 2-δ ≤ 2-b/2*(4:ℕ) by
        push_cast; linarith)
      rw [Real.rpow_sub (show 0 < (N:ℝ) by linarith) 2 (b/2*(4:ℕ)),Real.rpow_two] at h'
      rw [scale_power]
      exact (le_div_iff₀ (by positivity)).mp (hm'.trans h')
    rw [scale_power]
    exact (Real.rpow_le_rpow_of_exponent_le hN'.le
      (show b/2*(20:ℕ) ≤ η by push_cast; linarith)).trans hk
  exact h M K q a hd (hd.budget hn hN' hr)

theorem signed_iff (hE : EndBound) (hm : MobBound) (hS : Populated) :
    Truelsen ↔ SignedTests :=
  ⟨fun ht => (truelsen_two_sided hm ht).signed, signed_truelsen hE hm hS⟩

theorem two_sided_iff (hE : EndBound) (hm : MobBound) (hS : Populated) :
    Truelsen ↔ TwoSidedTests :=
  ⟨fun ht => truelsen_two_sided hm ht, fun ht => signed_truelsen hE hm hS ht.signed⟩

end BeyondBox.SignedTest
