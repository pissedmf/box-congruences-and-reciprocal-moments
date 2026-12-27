module

public import BeyondBox.GranvilleCount.Fraction

/-!
# The same finite CRT and projection identities for both dimensions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

structure CRTSystem (X : Type) (R : ℕ → Type) [∀ q, AddCommGroup (R q)] where
  c : ∀ q, X → R q
  fin : ∀ q, NeZero q → Fintype (R q)
  onto : ∀ q, Function.Surjective (c q)
  project : ∀ {m n}, m ∣ n → ∃ f : R n →+ R m, ∀ x, f (c n x) = c m x
  crt : ∀ {m n}, m.Coprime n → ∃ e : R (m*n) ≃ R m × R n,
    ∀ x, e (c (m*n) x) = (c m x, c n x)

def lineSystem : CRTSystem ℤ ZMod where
  c _ x := x
  fin := fun _ _ ↦ inferInstance
  onto _ := ZMod.intCast_surjective
  project := fun {m n} h ↦ ⟨(ZMod.castHom h (ZMod m)).toAddMonoidHom, fun x ↦ map_intCast (ZMod.castHom h (ZMod m)) x⟩
  crt := by
    intro m n hc
    refine ⟨(ZMod.chineseRemainder hc).toEquiv, fun x ↦ ?_⟩
    exact map_intCast (ZMod.chineseRemainder hc) x

def planeSystem : CRTSystem Vector Residue where
  c := reduce
  fin := fun _ _ ↦ inferInstance
  onto := by
    rintro q ⟨u,v⟩
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨y,rfl⟩ := ZMod.intCast_surjective v
    exact ⟨(x,y),rfl⟩
  project := by
    intro m n h
    let f := (ZMod.castHom h (ZMod m)).toAddMonoidHom
    refine ⟨f.prodMap f, fun x ↦ ?_⟩
    exact Prod.ext (map_intCast (ZMod.castHom h (ZMod m)) x.1)
      (map_intCast (ZMod.castHom h (ZMod m)) x.2)
  crt := by
    intro m n hc
    let e := (ZMod.chineseRemainder hc).toEquiv
    refine ⟨(e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _), fun x ↦ ?_⟩
    have h (t : ℤ) : e (t:ZMod (m*n)) = ((t:ZMod m), (t:ZMod n)) :=
      map_intCast (ZMod.chineseRemainder hc) t
    change (((e (x.1:ZMod (m*n))).1,(e (x.2:ZMod (m*n))).1),
      ((e (x.1:ZMod (m*n))).2,(e (x.2:ZMod (m*n))).2)) = _
    rw [h,h]
    rfl

namespace CRTSystem

variable {X : Type} {R : ℕ → Type} [∀ q, AddCommGroup (R q)]
  (S : CRTSystem X R) {m n : ℕ} {P Q : X → Prop}

def Periodic (q : ℕ) (P : X → Prop) : Prop :=
  ∀ x y, S.c q x = S.c q y → (P x ↔ P y)

theorem Periodic.lift {S : CRTSystem X R} (h : S.Periodic m P) (hd : m ∣ n) :
    S.Periodic n P := by
  obtain ⟨f,hf⟩ := S.project hd
  intro x y he
  apply h
  rw [← hf, ← hf, he]

def prob (q : ℕ) (P : X → Prop) : ℝ :=
  if h : q = 0 then 0 else
    let _ := S.fin q ⟨h⟩
    fraction (classSet (S.c q) P)

theorem prob_eq (q : ℕ) [NeZero q] (P : X → Prop) :
    let _ := S.fin q inferInstance
    S.prob q P = fraction (classSet (S.c q) P) := dite_eq_right (NeZero.ne q)

theorem prob_nonneg (q : ℕ) (P : X → Prop) : 0 ≤ S.prob q P := by
  rw [prob]
  split
  · exact le_rfl
  · rename_i h
    let _ := S.fin q ⟨h⟩
    exact fraction_nonneg _

theorem prob_mono (q : ℕ) (h : ∀ x, P x → Q x) : S.prob q P ≤ S.prob q Q := by
  rw [prob, prob]
  split
  · exact le_rfl
  · rename_i hn
    let _ := S.fin q ⟨hn⟩
    exact fraction_mono (classSet_mono _ h)

theorem prob_true (q : ℕ) (hq : q ≠ 0) : S.prob q (fun _ ↦ True) = 1 := by
  let : NeZero q := ⟨hq⟩
  let _ := S.fin q inferInstance
  rw [prob_eq, show classSet (S.c q) (fun _ ↦ True) = univ from ?_, fraction_univ]
  ext y
  obtain ⟨x,rfl⟩ := S.onto _ y
  rw [classSet_mem (fun _ _ _ ↦ Iff.rfl), iff_true_intro (mem_univ _)]

theorem prob_lift (hd : m ∣ n) (hn : n ≠ 0) (hp : S.Periodic m P) :
    S.prob n P = S.prob m P := by
  let : NeZero n := ⟨hn⟩
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hn hd⟩
  let _ := S.fin n inferInstance
  let _ := S.fin m inferInstance
  obtain ⟨f,hf⟩ := S.project hd
  rw [prob_eq, prob_eq]
  refine fraction_projection f ?_ ?_
  · intro y
    obtain ⟨x,rfl⟩ := S.onto _ y
    exact ⟨_,hf x⟩
  · intro y
    obtain ⟨x,rfl⟩ := S.onto _ y
    rw [hf, classSet_mem (hp.lift hd), classSet_mem hp]

theorem prob_crt (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : S.Periodic m P) (hq : S.Periodic n Q) :
    S.prob (m*n) (fun x ↦ P x ∧ Q x) = S.prob m P * S.prob n Q := by
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  let : NeZero (m*n) := ⟨mul_ne_zero hm hn⟩
  let _ := S.fin n inferInstance
  let _ := S.fin m inferInstance
  let _ := S.fin (m*n) inferInstance
  obtain ⟨e,he⟩ := S.crt hc
  have hpq : S.Periodic (m*n) (fun x ↦ P x ∧ Q x) := fun x y h ↦
    and_congr (hp.lift (dvd_mul_right _ _) x y h) (hq.lift (dvd_mul_left _ _) x y h)
  rw [prob_eq, prob_eq, prob_eq]
  refine fraction_crt e ?_
  intro y
  obtain ⟨x,rfl⟩ := S.onto _ y
  rw [classSet_mem hpq, he, classSet_mem hp, classSet_mem hq]

end CRTSystem

end BeyondBox.GranvilleCount
