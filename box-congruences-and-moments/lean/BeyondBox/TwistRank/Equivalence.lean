module

public import BeyondBox.TwistRank.Full

/-!
# Composition and inverse of equivalences of binary covers
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

namespace Mobius

open BeyondBox.TwistKummer

variable (M N : Mobius) {g h k n : ℕ}

def identity : Mobius := ⟨1,0,0,1,by norm_num⟩

def compose : Mobius where
  a := M.a*N.a+M.b*N.c
  b := M.a*N.b+M.b*N.d
  c := M.c*N.a+M.d*N.c
  d := M.c*N.b+M.d*N.d
  nonsingular := by
    convert mul_ne_zero M.nonsingular N.nonsingular using 1
    ring

theorem transform_const (s : ℚ) {F : ℚ[X]} (hd : F.natDegree ≤ n) :
    M.transform n (C s*F) = C s * M.transform n F := by
  apply M.ext_regular
  intro x y hxy
  rw [M.eval_transform ((natDegree_C_mul_le s F).trans hd) hxy,
    eval_mul,eval_mul,M.eval_transform hd hxy,eval_C,eval_C,mul_assoc]

theorem compose_at {x y : ℚ} (hxy : N.At x y) :
    (M.compose N).num.eval x = M.num.eval y * N.den.eval x ∧
    (M.compose N).den.eval x = M.den.eval y * N.den.eval x := by
  have he := hxy.2
  simp only [compose,num,den,eval_add,eval_mul,eval_C,eval_X] at he ⊢
  constructor
  · linear_combination M.a * he
  · linear_combination M.c * he

theorem transform_comp {F : ℚ[X]} (hd : F.natDegree ≤ n) :
    (M.compose N).transform n F = N.transform n (M.transform n F) := by
  by_contra hne
  obtain ⟨x,hx,hd₁,hd₂⟩ := ((eventually_cofinite_not_isRoot (sub_ne_zero.mpr hne)).and
    ((eventually_cofinite_not_isRoot N.den_ne).and
      (eventually_cofinite_not_isRoot (M.compose N).den_ne))).exists
  let y := N.num.eval x / N.den.eval x
  have hxy : N.At x y :=
    ⟨hd₁,(div_mul_cancel₀ _ (show N.den.eval x ≠ 0 from hd₁)).symm⟩
  obtain ⟨hn,he⟩ := M.compose_at N hxy
  have hdn : (M.compose N).den.eval x ≠ 0 := hd₂
  have hm : M.den.eval y ≠ 0 := left_ne_zero_of_mul (he ▸ hdn)
  let z := M.num.eval y / M.den.eval y
  have hyz : M.At y z := ⟨hm,(div_mul_cancel₀ _ hm).symm⟩
  have hxz : (M.compose N).At x z := ⟨hdn,by rw [hn,hyz.2,he,mul_assoc]⟩
  apply hx
  rw [IsRoot,eval_sub,sub_eq_zero,(M.compose N).eval_transform hd hxz,
    N.eval_transform (M.degree_transform hd) hxy,M.eval_transform hd hyz,he,mul_pow,mul_assoc]

theorem equivalent_refl (F : BinaryForm g) : identity.Equivalent F F := by
  refine ⟨rfl,1,one_ne_zero,?_⟩
  apply identity.ext_regular
  intro x y hxy
  have h : x = y := by simpa [identity,den,num] using hxy.2
  rw [identity.eval_pull F hxy]
  simp [identity,den,h]

theorem Equivalent.symm {M : Mobius} {F : BinaryForm g} {G : BinaryForm h}
    (e : M.Equivalent F G) : M.adj.Equivalent G F := by
  obtain ⟨rfl,s,hs,he⟩ := e
  have ha := M.adj_transform (regular G).upper
  rw [← M.pull_transform,he,M.adj.transform_const (s^2) (regular F).upper,
    ← M.adj.pull_transform] at ha
  refine ⟨rfl,(M.a*M.d-M.b*M.c)^(g+1)/s,div_ne_zero (pow_ne_zero _ M.nonsingular) hs,?_⟩
  have hne : C (s^2) ≠ (0 : ℚ[X]) := C_ne_zero.mpr (pow_ne_zero _ hs)
  apply mul_left_cancel₀ hne
  rw [ha, ← mul_assoc,← map_mul,div_pow,← pow_mul,show (g+1)*2=2*g+2 by omega]
  have heq : s^2*((M.a*M.d-M.b*M.c)^(2*g+2)/s^2) = (M.a*M.d-M.b*M.c)^(2*g+2) := by
    field_simp
  rw [heq]

theorem Equivalent.trans {M N : Mobius} {F : BinaryForm g} {G : BinaryForm h}
    {H : BinaryForm k} (e : M.Equivalent F G) (e' : N.Equivalent G H) :
    (N.compose M).Equivalent F H := by
  obtain ⟨rfl,s,hs,he⟩ := e
  obtain ⟨rfl,t,ht,ht'⟩ := e'
  refine ⟨rfl,t*s,mul_ne_zero ht hs,?_⟩
  rw [pull_transform, N.transform_comp M (regular H).upper, ← N.pull_transform, ht',
    M.transform_const _ (regular G).upper, ← M.pull_transform, he,
    mul_pow,map_mul,mul_assoc]

end Mobius
end BeyondBox.TwistRank
