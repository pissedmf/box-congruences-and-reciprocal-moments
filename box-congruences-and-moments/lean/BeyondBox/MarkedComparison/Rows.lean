module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import BeyondBox.MarkedComparison.Search
public import BeyondBox.MarkedComparison.Chart

/-!
# Residual tuples and the adaptive partition of the marked coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {κ ι : Type*}

def restore (i : κ) (y : κ → ℕ) (m : ℕ) := fun l => if l = i then m * y l else y l
def remove (i : κ) (x : κ → ℕ) (m : ℕ) := fun l => if l = i then x l / m else x l

@[simp] theorem restore_self (i : κ) (y : κ → ℕ) (m : ℕ) : restore i y m i = m * y i := by
  simp [restore]

@[simp] theorem remove_self (i : κ) (x : κ → ℕ) (m : ℕ) : remove i x m i = x i / m := by
  simp [remove]

theorem restore_remove {i : κ} {x : κ → ℕ} {m : ℕ} (h : m ∣ x i) :
    restore i (remove i x m) m = x := by
  funext l
  by_cases he : l = i
  · subst l
    rw [restore_self, remove_self, Nat.mul_div_cancel' h]
  · simp [restore,remove,he]

theorem remove_restore (i : κ) (y : κ → ℕ) {m : ℕ} (hm : 0 < m) :
    remove i (restore i y m) m = y := by
  funext l
  by_cases he : l = i
  · subst l
    rw [remove_self, restore_self, Nat.mul_div_cancel_left _ hm]
  · simp [restore,remove,he]

theorem prod_restore [Fintype κ] (i : κ) (y : κ → ℕ) (m : ℕ) :
    ∏ l, restore i y m l = m * ∏ l, y l := by
  rw [← mul_prod_erase _ (restore i y m) (mem_univ i), restore_self,
    ← mul_prod_erase _ y (mem_univ i), mul_assoc]
  congr 2
  exact prod_congr rfl fun l hl => by simp [restore, (mem_erase.mp hl).1]

namespace Search.Labels

variable [Fintype ι] [DecidableEq ι] {S : Search κ} {t : Tag} {A : S.Labels t ι}
  {p : ι → ℕ} (hp : p ∈ Fintype.piFinset A.bands) (y : κ → ℕ)

include hp in
theorem prior_iff :
    S.prior (restore (S.coord t.1) y (∏ i, p i)) t.1 ↔ S.prior y t.1 := by
  unfold Search.prior Search.pass
  refine forall_congr' fun l => forall_congr' fun hl => forall_congr' fun hlt => ?_
  by_cases he : S.coord l = S.coord t.1
  · have heq : occupied (S.indices l) (S.band l) ((∏ i, p i) * y (S.coord t.1)) =
        occupied (S.indices l) (S.band l) (y (S.coord t.1)) := by
      refine filter_congr fun j hj => ?_
      rw [A.separated.hits_other hp _ (S.prime _ hl _ hj)
        (A.previous_disjoint hl hj he (Or.inl hlt.ne))]
    rw [he, restore_self, heq]
  · simp [restore,he]

include hp in
theorem earlier_iff :
    earlierEmpty (S.indices t.1) (S.band t.1) t.2 ((∏ i, p i) * y (S.coord t.1)) ↔
      earlierEmpty (S.indices t.1) (S.band t.1) t.2 (y (S.coord t.1)) := by
  refine forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => forall_congr' fun hn => ?_
  rw [A.separated.hits_other hp _ (S.prime _ A.good.1 _ hj)
    (A.previous_disjoint A.good.1 hj rfl (Or.inr hn))]

include hp in
theorem chosen_iff :
    S.chosen (restore (S.coord t.1) y (∏ i, p i)) t ↔ S.gate y t := by
  have ht : ∀ j ∈ t.2, (hits (S.band t.1 j) ((∏ i, p i) * y (S.coord t.1))).Nonempty := by
    intro j hj
    obtain ⟨i,rfl⟩ := A.onto j hj
    change (hits (A.bands i) _).Nonempty
    rw [A.separated.hits_restore hp]
    exact insert_nonempty _ _
  unfold Search.chosen Search.gate
  rw [prior_iff hp y, restore_self, wins_iff A.good.2.1 A.good.2.2, earlier_iff hp y]
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩, fun h => ⟨A.good.1,h.1,ht,h.2⟩⟩

end Search.Labels

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ : Type*} [Fintype ι] {S : Search κ} {t : Tag}

namespace Search.Labels

variable (A : S.Labels t (Option ι))

def full (Ω : Finset (κ → ℕ)) := Ω.filter (fun x => S.chosen x t)

def valid (x : κ → ℕ) := choices A.bands (x (S.coord t.1))

def eraseAt (x : κ → ℕ) (p : Option ι → ℕ) := remove (S.coord t.1) x (∏ i, p i)
def putAt (y : κ → ℕ) (p : Option ι → ℕ) := restore (S.coord t.1) y (∏ i, p i)

def rows (Ω : Finset (κ → ℕ)) :=
  (full (S := S) (t := t) Ω).biUnion fun x =>
    (A.valid x).image fun p => eraseAt (S := S) (t := t) x p

variable {Ω : Finset (κ → ℕ)} {x y : κ → ℕ} {p : Option ι → ℕ}

theorem restore_valid (h : p ∈ A.valid x) :
    putAt (S := S) (t := t) (eraseAt (S := S) (t := t) x p) p = x :=
  restore_remove ((A.separated.mem_choices _).mp h).2

theorem remove_valid (h : p ∈ Fintype.piFinset A.bands) (y : κ → ℕ) :
    eraseAt (S := S) (t := t) (putAt (S := S) (t := t) y p) p = y :=
  remove_restore _ _ (prod_pos fun i _ =>
    (A.separated.prime i _ (Fintype.mem_piFinset.mp h i)).pos)

theorem valid_put (h : p ∈ Fintype.piFinset A.bands) (y : κ → ℕ) :
    p ∈ A.valid (putAt (S := S) (t := t) y p) := by
  apply (A.separated.mem_choices _).mpr
  exact ⟨h, by rw [putAt,restore_self]; exact dvd_mul_right _ _⟩

theorem gate_of_row (hy : y ∈ A.rows Ω) : S.gate y t := by
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  have ha := ((A.separated.mem_choices _).mp hp).1
  apply (chosen_iff (A := A) ha _).mp
  have he := A.restore_valid hp
  unfold putAt at he
  rw [he]
  exact (mem_filter.mp hx).2

theorem row_source (hy : y ∈ A.rows Ω) :
    ∃ x ∈ full (S := S) (t := t) Ω, ∃ p ∈ A.valid x,
      eraseAt (S := S) (t := t) x p = y := by
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  exact ⟨x,hx,mem_image.mp hy⟩

theorem row_pos [Fintype κ] (hΩ : ∀ x ∈ Ω, 0 < ∏ i, x i) (hy : y ∈ A.rows Ω) :
    0 < ∏ i, y i := by
  obtain ⟨x,hx,p,hp,rfl⟩ := A.row_source hy
  have ht := hΩ x (mem_filter.mp hx).1
  have he := A.restore_valid hp
  unfold putAt at he
  have hprod := congrArg (fun v : κ → ℕ => ∏ i, v i) he
  rw [prod_restore] at hprod
  rw [← hprod] at ht
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
  exact (lt_irrefl _ ht)

end Search.Labels

open Search.Labels

/-- Cell membership is exactly membership in the original box together with
the recorded label. Endpoints may depend on every component of the row. -/
structure Partition (A : S.Labels t (Option ι)) (Ω : Finset (κ → ℕ)) (γ : Type*) where
  cells : (κ → ℕ) → Finset γ
  lo : (κ → ℕ) → γ → ℕ
  hi : (κ → ℕ) → γ → ℕ
  identify : (κ → ℕ) → ℕ → γ
  ordered : ∀ y ∈ A.rows Ω, ∀ c ∈ cells y, lo y c ≤ hi y c
  exactCell : ∀ y ∈ A.rows Ω, ∀ p ∈ Fintype.piFinset A.bands, ∀ c : γ,
    (putAt (S := S) (t := t) y p ∈ Ω ∧ identify y (∏ i, p i) = c) ↔
      c ∈ cells y ∧ lo y c < ∏ i, p i ∧ ∏ i, p i ≤ hi y c

namespace Partition

variable {A : S.Labels t (Option ι)} {Ω : Finset (κ → ℕ)} (C : Partition A Ω γ)

def chart [Fintype κ] (hΩ : ∀ x ∈ Ω, 0 < ∏ i, x i) : Chart ι κ (κ → ℕ) γ where
  P := A.bands
  Z := A.rows Ω
  H := (A.rows Ω).image fun y => ∏ i, y i
  f := id
  g := fun y => ∏ i, y i
  C := C.cells
  L := C.lo
  R := C.hi
  hpos := by
    intro h hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact A.row_pos hΩ hy
  hinj := fun _ _ _ _ h => h
  hf := fun _ _ => rfl
  hg := fun y hy => mem_image_of_mem _ hy
  prime := A.separated.prime
  hab := C.ordered

end Partition

end BeyondBox.MarkedComparison
