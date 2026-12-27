module

public import BoxMoments.Geometry.Choice

/-!
# A stable support above an arbitrary fixed exponent
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BoxMoments.Asymptotic BoxMoments.Support BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {A B ι K : Type*} [Field K] {E : GroupOf A} {S : Scale} {α σ β : ℝ}

theorem many (hb : α < β) (h : ∀ᶠ i in U, (S.N i:ℝ)^β ≤ (E i).card) :
    Many S α E := by
  intro C
  filter_upwards [S.compare hb C,h] with i hi hh
  exact hi.trans_le hh

/-- A fixed witness from a finite list works on a large subfamily. -/
theorem common (h : Many S α E) (P : B → ℕ → A → Prop) (s : Finset B)
    (hs : ∀ᶠ i in U, ∀ x ∈ E i, ∃ b ∈ s, P b i x) :
    ∃ b ∈ s, Many S α (fun i => (E i).filter (P b i)) := by
  induction s using Finset.induction_on generalizing E with
  | empty =>
    obtain ⟨i,hi,h'⟩ := ((h 0).and hs).exists
    rw [Nat.cast_zero,zero_mul] at hi
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hi)
    simpa using h' x hx
  | insert b s hb ih =>
    rcases h.partition (P b) with hh|hh
    · exact ⟨b,mem_insert_self _ _,hh⟩
    have hs' : ∀ᶠ i in U, ∀ x ∈ (E i).filter (fun x => ¬ P b i x), ∃ a ∈ s, P a i x := by
      filter_upwards [hs] with i hi x hx
      obtain ⟨he,hne⟩ := mem_filter.mp hx
      obtain ⟨a,ha,hp⟩ := hi x he
      exact ⟨a,(mem_insert.mp ha).resolve_left (fun e => hne (e ▸ hp)),hp⟩
    obtain ⟨a,ha,hm⟩ := ih hh hs'
    refine ⟨a,mem_insert_of_mem ha,hm.mono (Eventually.of_forall fun i x hx => ?_)⟩
    obtain ⟨he,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,hp⟩

/-- The height-drop proof of Support.minimal with an absolute lower
threshold σ preserved. In particular the β loss needed for support
stability can be chosen independently of the selection exponent. -/
theorem above [Nonempty A] [Fintype ι] (R : Reading E ι K) (h : Many S α E)
    (hs : 0 ≤ σ) (ha : σ < α) :
    ∃ (t β : ℝ) (T : GroupOf A), σ ≤ t ∧ 0 < β ∧ Stable S R T t β := by
  let n := Fintype.card ι
  let β := (α-σ)/((n:ℝ)+1)
  have hb : 0 < β := div_pos (sub_pos.mpr ha) (by positivity)
  have hx : ((n:ℝ)+1)*β = α-σ := by unfold β; field_simp
  let f (k : ℕ) := α - k * β
  have hf (k : ℕ) (hk : k ≤ n) : σ ≤ f k := by
    unfold f
    linarith only [hx,hb,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb.le]
  let P (k : ℕ) := ∃ T, Within T E ∧ Many S (f k) T ∧
    (R.relations T).IsPrime ∧ (k : ℕ∞) ≤ (R.relations T).height
  have h0 : P 0 := by
    obtain ⟨V,hv,hm,hp⟩ := R.prime_piece h (.refl E)
    exact ⟨V,hv,by simpa [f] using hm,hp,by simp⟩
  let k := Nat.findGreatest P n
  obtain ⟨T,ht,hm,hp,hk⟩ := Nat.findGreatest_spec (Nat.zero_le n) h0
  have hl : k+1 ≤ n := R.dim_bound hm (hs.trans (hf k (Nat.findGreatest_le n))) ht hp hk
  have he : f (k+1) + β = f k := by simp only [f,Nat.cast_add,Nat.cast_one]; ring
  refine ⟨f (k+1),β,T,hf _ hl,hb,ht,hs.trans (hf _ hl),he.symm ▸ hm,hp,?_⟩
  intro V hv hu
  refine le_antisymm ?_ (R.reverse hv)
  by_contra hn
  obtain ⟨W,hw,hw',hw''⟩ := R.prime_piece hu (hv.trans ht)
  have hlt : R.relations T < R.relations W :=
    (lt_of_le_not_ge (R.reverse hv) hn).trans_le (R.reverse hw)
  have hh : P (k+1) := by
    refine ⟨W,hw.trans (hv.trans ht),hw',hw'',?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left hk 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  exact (Nat.lt_irrefl k) (Nat.le_findGreatest hl hh)

structure StableFibre (S : Scale) (ι : Type) [Fintype ι] (σ : ℝ) (E : Sites ι) where
  V : Fibre S ι
  T : Sites ι
  bound : Bounded S E
  τ : ℝ
  β : ℝ
  floor : σ ≤ τ
  slack : 0 < β
  stable : Stable S bound.reading T τ β
  ideal : V.ideal = bound.reading.relations T
  member : ∀ᶠ i in U, ∀ x ∈ T i, V.contains i x

theorem fibre {ι : Type} [Fintype ι] {E : Sites ι} (h : Many S α E)
    (hs : 0 ≤ σ) (ha : σ < α) (hb : Bounded S E) :
    Nonempty (StableFibre S ι σ E) := by
  obtain ⟨t,u,T,ht,hu,hT⟩ := above hb.reading h hs ha
  obtain ⟨V,hv,hm⟩ := Fibre.extract hT hu.le
  exact ⟨V,T,hb,t,u,ht,hu,hT,hv,hm⟩

end BeyondBox.MomentGeometry.Arithmetic
