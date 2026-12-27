import CharTwo.LocalConnectedGenerate

/-!
# Connectedness of root lines and split tori

Clearing a monomial denominator gives a polynomial identity on
the units. A single-coordinate multiplicative line is connected.
These lines generate the points of the torus.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Polynomial CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {F : G.Flag} {a : F.P}

namespace Hull

theorem connected_test (S : Set (G.Point K)) (hs : S.Nonempty)
    (h : ∀ a b : A, (∀ x ∈ S, x.eval a * x.eval b = 0) →
      (∀ x ∈ S, x.eval a = 0) ∨ (∀ x ∈ S, x.eval b = 0)) : G.Connected S := by
  refine ⟨hs,?_⟩
  intro U V hu hv hc _
  by_contra! hp
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hp.1
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hp.2
  obtain ⟨f,hf,hn,he⟩ := hu _ hx'
  obtain ⟨g,hg,hm,hg'⟩ := hv _ hy'
  obtain ⟨a,ha⟩ := hf.represent
  obtain ⟨b,hb⟩ := hg.represent
  have ht (z : G.Point K) (hz : z ∈ S) : z.eval a * z.eval b = 0 := by
    rw [← ha,← hb]
    rcases hc hz with hz'|hz'
    · rw [he _ hz',zero_mul]
    · rw [hg' _ hz',mul_zero]
  exact (h a b ht).elim (fun k => hn ((ha x).trans (k x hx)))
    (fun k => hm ((hb y).trans (k y hy)))

theorem denominator {ι : Type} (S : Finset ι) (c : ι → K) (w : ι → ℤ) :
    ∃ (n : ℕ) (p : K[X]), ∀ x : Kˣ,
      p.eval (x : K) = (x : K)^n * (∑ i ∈ S, c i * ((x ^ w i : Kˣ) : K)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,fun x => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨n,p,hp⟩ := ih
    let m := (-w i).toNat
    have ht : ↑(m + n : ℕ) + w i ≥ 0 := by dsimp only [m];omega
    let q : K[X] := C (c i) * X^(↑(m + n : ℕ) + w i).toNat
    refine ⟨m+n,q + X^m * p,fun x => ?_⟩
    rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_pow,eval_X,hp,Finset.sum_insert hi,mul_add,← mul_assoc,
      ← pow_add]
    apply congrArg (· + _)
    rw [mul_left_comm ((x : K)^(m+n)),
      ← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg ht,zpow_add,zpow_natCast,
      Units.val_mul,Units.val_pow_eq_pow_val]

variable [Infinite K]

theorem units_connected (f : Kˣ → G.Point K)
    (h : ∀ a, ∃ (n : ℕ) (p : K[X]), ∀ x : Kˣ, p.eval (x : K) = (x : K)^n * (f x).eval a) :
    G.Connected (Set.range f) := by
  apply connected_test _ (Set.range_nonempty f)
  intro a b hz
  obtain ⟨m,p,hp⟩ := h a
  obtain ⟨n,q,hq⟩ := h b
  have he : X * (p*q) = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_X,eval_mul,eval_zero]
    by_cases hx : x = 0
    · rw [hx,zero_mul]
    let y := Units.mk0 x hx
    change x * (p.eval (y : K) * q.eval (y : K)) = 0
    rw [hp,hq,mul_mul_mul_comm,hz _ ⟨y,rfl⟩,mul_zero,mul_zero]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero) with hp' | hq'
  · left
    rintro _ ⟨x,rfl⟩
    exact (mul_eq_zero.mp ((hp x).symm.trans (by rw [hp',eval_zero]))).resolve_left
      (pow_ne_zero _ x.ne_zero)
  right
  rintro _ ⟨x,rfl⟩
  exact (mul_eq_zero.mp ((hq x).symm.trans (by rw [hq',eval_zero]))).resolve_left
    (pow_ne_zero _ x.ne_zero)

end Hull

variable [Infinite K]

theorem Flag.Parameter.connected_line (p : F.Parameter a) : G.Connected (Set.range p.u) := by
  apply Hull.connected_test _ (Set.range_nonempty p.u)
  intro a b hz
  obtain ⟨f,hf⟩ := p.regular a
  obtain ⟨g,hg⟩ := p.regular b
  have h : f*g = 0 := Polynomial.funext fun x => by
    rw [eval_mul,hf,hg,eval_zero,hz _ ⟨x,rfl⟩]
  rcases mul_eq_zero.mp h with h|h
  · left
    rintro _ ⟨x,rfl⟩
    rw [← hf,h,eval_zero]
  right
  rintro _ ⟨x,rfl⟩
  rw [← hg,h,eval_zero]

theorem Torus.connected_points (T : G.Torus r) : G.Connected (T.τ.range : Set (G.Point K)) := by
  let f := fun (i : Fin r) (x : Kˣ) (j : Fin r) => if i = j then x else 1
  let S : Set (G.Point K) := {g | ∃ i x, T.τ (f i x) = g}
  have he : Subgroup.closure S = T.τ.range := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,x,rfl⟩
      exact ⟨_,rfl⟩
    rintro _ ⟨t,rfl⟩
    have ht : ∏ i, f i (t i) = t := by
      funext j
      rw [Finset.prod_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · exact ite_eq_left rfl
      · exact fun i _ h => ite_eq_right h
    change t ∈ (Subgroup.closure S).comap T.τ
    rw [← ht]
    apply Subgroup.prod_mem
    intro i _
    exact Subgroup.subset_closure (k := S) ⟨i,_,rfl⟩
  rw [← he]
  apply Hull.connected_generate
  rintro _ ⟨i,x,rfl⟩
  refine ⟨Set.range (fun z => T.τ (f i z)),?_,⟨1,?_⟩,⟨x,rfl⟩,?_⟩
  · apply Hull.units_connected
    intro a
    obtain ⟨S,c,h⟩ := T.regular a
    simp only [h,f,character_coord]
    exact Hull.denominator S c (fun a => a i)
  · change T.τ (f i 1) = 1
    rw [show f i 1 = 1 by funext j;simp [f],map_one]
  · rintro _ ⟨z,rfl⟩
    exact Subgroup.subset_closure ⟨i,z,rfl⟩

end
end CharTwo.AffineGroup
