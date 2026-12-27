module

public import BeyondBox.MovingSupports.Rows
public import BeyondBox.MovingSupports.Interpolate
public import BeyondBox.MovingSupports.Supply

/-!
# Uniform geometric inputs and common prime-window bounds
-/

@[expose] public section


noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P : Type} {N : ℕ}

/-- Data on the smooth affine charts of one fixed family. -/
structure MovingChart (X : ℕ → ℝ) (a b : ℝ) (A : ℕ → Finset P)
    (F : ℕ → Set P) (degree : ℕ → (P → ℚ) → Prop)
    (transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop) where
  red : ℕ → Reductions P N
  C : ℝ
  nonneg : 0 ≤ C
  sites : ∀ᶠ i in atTop, ∀ x ∈ A i, x ∈ F i
  smooth : ∀ᶠ i in atTop, ∀ p ∈ window (X i) a b, ∀ x ∈ A i, (red i).good p x →
    (red i).tangent p x ≠ 0 ∧ ∀ w, value ((red i).point p x) w = 0 →
      slope ((red i).tangent p x) w ≠ 0 → transverse i p w x

variable {X : ℕ → ℝ} {a b γ c : ℝ} {A : ℕ → Finset P} {F : ℕ → Set P}
    {degree : ℕ → (P → ℚ) → Prop}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}

/-- The height and counting hypotheses that fix the prime window. -/
structure Growth (X : ℕ → ℝ) (a b : ℝ) (A : ℕ → Finset P) : Prop where
  infinity : Tendsto X atTop atTop
  lower : 0 < a
  gap : a < b
  many : ∃ γ c : ℝ, b < γ ∧ 0 < c ∧ ∀ᶠ i in atTop, c * X i ^ γ ≤ (A i).card

namespace MovingChart

variable (G : MovingChart X a b A F degree transverse)

/-- Curve inputs. A bounded degree equation either vanishes identically
or cuts out boundedly many points, and reduction has at most O(p) images. -/
def Curve : Prop :=
  (∀ᶠ i in atTop, Nonempty (Chart (G.red i) (A i) (window (X i) a b) (X i) G.C)) ∧
  (∀ D, ∃ D₀ : ℕ, ∀ᶠ i in atTop,
    ∀ f, degree D f → (∃ x ∈ F i, f x ≠ 0) → ((A i).filter (fun x ↦ f x = 0)).card ≤ D₀) ∧
  ∃ B : ℕ, ∀ᶠ i in atTop, ∀ p ∈ window (X i) a b, ∀ T ⊆ A i,
    (∀ x ∈ T, (G.red i).good p x) →
    (T.image ((G.red i).point p)).card ≤ B*p ∧
    ∀ x ∈ T, ∀ y ∈ T, (G.red i).point p x = (G.red i).point p y →
      (G.red i).tangent p x = (G.red i).tangent p y

/-- Higher-dimensional inputs. Ranks can jump below the common bound.
For each size only a finite box of bivariate monomials is required. -/
def Higher : Prop :=
  (∀ D, ∃ H : ℕ, 0 < H ∧ ∀ᶠ i in atTop, Nonempty (Restrictions (F i) (degree D) H)) ∧
  ∀ n : ℕ, 0 < n → ∃ D, ∀ᶠ i in atTop,
    ∃ B : Chart (G.red i) (A i) (window (X i) a b) (X i) G.C,
      IndependentPair B (F i) (degree D) n

end MovingChart

def margin (a b : ℝ) := (b-a)/8

theorem Growth.common (h : Growth X a b A) (Nmin : ℕ)
    (C K T : ℝ) :
    ∀ᶠ i in atTop, 2 ≤ X i ∧ 0 < ((A i).card:ℝ) ∧
      4*(margin a b*log (X i)) ≤ ∑ p ∈ window (X i) a b, weight p ∧
      ∀ p ∈ window (X i) a b, p.Prime ∧ Nmin ≤ p ∧ X i ^ a ≤ (p:ℝ) ∧
        (p:ℝ) ≤ X i ^ b ∧ C ≤ margin a b * p ∧ K*p ≤ (A i).card ∧ T ≤ (p:ℝ) := by
  obtain ⟨γ,c,hγ,hc,hA⟩ := h.many
  have he : 0 < margin a b := div_pos (sub_pos.mpr h.gap) (by norm_num)
  have hw := growth_window h.infinity h.lower hγ hc hA K
    (max (Nmin:ℝ) (max T (C/margin a b)))
  filter_upwards [h.infinity.eventually_ge_atTop 2,hA,
    prime_mass h.infinity h.lower h.gap,hw] with i hi hi' hw' hp
  have hX : 0 < X i := by linarith
  refine ⟨hi,lt_of_lt_of_le (by positivity) hi',?_,?_⟩
  · unfold margin
    linarith
  intro p hmem
  obtain ⟨hpr,hlo,hhi⟩ := (mem_window hX.le).mp hmem
  obtain ⟨hbound,hsize⟩ := hp p hmem
  obtain ⟨hn,ht⟩ := max_lt_iff.mp hbound
  obtain ⟨ht',hc'⟩ := max_lt_iff.mp ht
  exact ⟨hpr,Nat.cast_le.mp hn.le,hlo.le,hhi,((div_lt_iff₀' he).mp hc').le,hsize,ht'.le⟩

end BeyondBox.MovingSupports

end

/-!
## A prime and transverse affine hyperplane for each fixed degree
-/


noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P : Type} {N : ℕ} {X : ℕ → ℝ} {a b : ℝ} {A : ℕ → Finset P}
    {F : ℕ → Set P} {degree : ℕ → (P → ℚ) → Prop}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}
    {G : MovingChart X a b A F degree transverse}

theorem cutTrace_zeros (A : Finset P) (f : P → ℚ) :
    cutTrace A {x | f x = 0} = A.filter (fun x ↦ f x = 0) := by
  ext x
  simp [cutTrace]

private theorem retained_nonempty {E T : Finset P}
    (ha : 0 < (E.card : ℝ)) (ht : E.card ≤ 2*T.card) : T.Nonempty := by
  have h : 0 < E.card := by exact_mod_cast ha
  exact card_pos.mp (by omega)

theorem MovingChart.Curve.select (h : G.Curve) (hg : Growth X a b A) :
    TransverseSelection N X a b A F degree transverse := by
  intro D Nmin
  obtain ⟨hchart,hcut,B,hred⟩ := h
  obtain ⟨D₀,hzero⟩ := hcut D
  have he : 0 < margin a b := div_pos (sub_pos.mpr hg.gap) (by norm_num)
  have hc := hg.common Nmin G.C (2*B*(D₀+1) : ℕ) 0
  filter_upwards [hchart,hzero,hred,hc,G.smooth] with i hi hz hr hc' hsm
  obtain ⟨hX,ha,hweight,hp⟩ := hc'
  obtain ⟨chart⟩ := hi
  obtain ⟨p,hp',T,ht,hhalf,hgood⟩ := chart.selectGood
    (fun p h ↦ (hp p h).1) ha hX G.nonneg he
    (fun p h ↦ (hp p h).2.2.2.2.1) hweight
  obtain ⟨hpr,hmin,hlo,hhi,_,hsize,_⟩ := hp p hp'
  have : Fact p.Prime := ⟨hpr⟩
  have hsize' : 2*B*(D₀+1)*p ≤ (A i).card := by exact_mod_cast hsize
  have hcard : B*p*(D₀+1) ≤ T.card := by
    have heq : 2*B*(D₀+1)*p = 2*(B*p*(D₀+1)) := by ring
    omega
  obtain ⟨hcount,hconsistent⟩ := hr _ hp' T ht hgood
  obtain ⟨w,hw,U,hu,hu',hint⟩ := curve_select ht (retained_nonempty ha hhalf)
    _ _ hz _ _ (fun x hx ↦ (hsm p hp' x (ht hx) (hgood x hx)).1)
    hconsistent hcount hcard
  refine ⟨p,hpr,hmin,hlo,hhi,w,hw,U,hu.trans ht,?_,hint⟩
  exact fun x hx ↦ (hsm p hp' x (ht (hu hx)) (hgood x (hu hx))).2 w (hu' x hx).1 (hu' x hx).2

theorem MovingChart.Higher.select (h : G.Higher) (hg : Growth X a b A)
    (hb : Barthe) (he : PolynomialEscape A F degree) :
    TransverseSelection N X a b A F degree transverse := by
  intro D Nmin
  obtain ⟨H,hH,hbasis⟩ := h.1 D
  let K : ℝ := 32 * (H:ℝ)^2
  have hK : 0 < K := by unfold K; positivity
  have hε : 0 < margin a b := div_pos (sub_pos.mpr hg.gap) (by norm_num)
  have hC := G.nonneg
  obtain ⟨n,hn,hchoice⟩ := choose_degree hK (by positivity : 0 ≤ 2*G.C+1) hε
  obtain ⟨D₀,hpair⟩ := h.2 n hn
  let T₀ := max (8*(H:ℝ)) ((n:ℝ)^2/(2*K))
  have hc := hg.common Nmin G.C (2*K) T₀
  have hf := (tendsto_log_atTop.comp hg.infinity).eventually_ge_atTop
    (log (Fintype.card (Equiv.Perm (Index n))))
  filter_upwards [hc,hf,hpair,hbasis,G.sites,G.smooth,
    he D₀ (tolerance n) (by unfold tolerance; positivity),
    he D (1/(2*(H:ℝ))) (by positivity)] with i hi hf' hpair' hB hs hsm he' he''
  obtain ⟨hX,ha,hweight,hp⟩ := hi
  simp_rw [cutTrace_zeros] at he' he''
  obtain ⟨chart,hpair''⟩ := hpair'
  obtain ⟨B⟩ := hB
  have ht (p) (hp' : p ∈ window (X i) a b) : T₀ ≤ (p:ℝ) := (hp p hp').2.2.2.2.2.2
  have hs' (p) (hp' : p ∈ window (X i) a b) : (n:ℝ)^2 ≤ 2*K*p :=
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans (ht p hp'))
  obtain ⟨p,hp',T,hT,hhalf,hgood,hclass⟩ := chart.selectLight
    (fun p h ↦ (hp p h).1) ha hX hC hK hε hn hchoice hs'
    (fun p h ↦ (hp p h).2.2.2.2.2.1) (fun p h ↦ (hp p h).2.2.2.2.1)
    hweight hf' hpair'' he'
  obtain ⟨hpr,hmin,hlo,hhi,_,_,hsize⟩ := hp p hp'
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨w,hw,U,hu,hu',hint⟩ := B.light hb hs hT hhalf
    (retained_nonempty ha hhalf) he'' ((le_max_left _ _).trans hsize)
    ((G.red i).point p) ((G.red i).tangent p)
    (fun x hx ↦ (hsm p hp' x (hT hx) (hgood x hx)).1) hclass
  refine ⟨p,hpr,hmin,hlo,hhi,w,hw,U,hu.trans hT,?_,hint⟩
  exact fun x hx ↦ (hsm p hp' x (hT (hu hx)) (hgood x (hu hx))).2 w (hu' x hx).1 (hu' x hx).2

theorem MovingChart.select (h : G.Curve ∨ G.Higher) (hg : Growth X a b A)
    (hb : Barthe) (he : PolynomialEscape A F degree) :
    TransverseSelection N X a b A F degree transverse :=
  h.elim (fun hc ↦ hc.select hg) (fun hh ↦ hh.select hg hb he)

end BeyondBox.MovingSupports

end
