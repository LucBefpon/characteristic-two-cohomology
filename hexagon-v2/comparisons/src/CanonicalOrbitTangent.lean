import CanonicalOrbitSymbol

/-!
# The order of the squared Cartier operator

At any point where its highest commutator is nonzero, its slots give
independent tangent tests by alternation. They detect the entire tangent
space because all values of the original operator are squares.
-/

namespace CanonicalOrbit.Commutator
noncomputable section
open PhaseTwo.ManuscriptVolume (Jacobian)
open PhaseTwo.ManuscriptPicard (poly)
open scoped Classical
set_option autoImplicit false
variable {K R ι : Type} [CommRing R] {T : R →+ R} {n : ℕ}

open CharTwo.AffineGroup.OrbitRank PhaseTwo.OrbitFieldGradedLocal
open CharTwo.Vertex.FRegular PhaseTwo.ManuscriptPicard
open Module

variable [CharP R 2] {C : R →+ R}

def squared (C : R →+ R) : R →+ R := (frobenius R 2).toAddMonoidHom.comp C

theorem squared_apply (C : R →+ R) (a : R) : squared C a = (C a)^2 := rfl

theorem squared_linear (h : FLinear 1 C) : OverSquares (squared C) := by
  intro a z
  rw [squared_apply,squared_apply,h.square,mul_pow]

variable [Field K] [Algebra K R] [CharP K 2] {p : R →ₐ[K] K} {x : Fin n → R}

theorem killed (v : tangentSpace p) (l : List R) (h : ∀ a ∈ l, v.val a = 0) (z : R) :
    v.val (iter (squared C) l z) = 0 := by
  induction l generalizing z with
  | nil =>
    change v.val ((C z)^2) = 0
    rw [sq,v.property,← two_mul,show (2 : K) = 0 from CharP.cast_eq_zero K 2,zero_mul]
  | cons a l ih =>
    have ht : ∀ b ∈ l, v.val b = 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [iter_cons,delta_apply,map_sub,ih ht,v.property,ih ht,h a List.mem_cons_self,
      mul_zero,mul_zero,zero_add,sub_zero]

theorem tangent_test (h : Order (squared C) n) (hx : p (symbol (squared C) n x) ≠ 0)
    (v : tangentSpace p) (hv : ∀ i, v.val (x i) = 0) (z : R) : v.val z = 0 := by
  have he (a : R) := killed (C := C) v (dirs Finset.univ x) (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact hv i) a
  have hz : v.val (symbol (squared C) n x) = 0 := he 1
  have ht := he z
  rw [h.formula,v.property,hz,mul_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left hx

theorem tangent_upper (h : Order (squared C) n) (hx : p (symbol (squared C) n x) ≠ 0) :
    finrank K (tangentSpace p) ≤ n := by
  let f : tangentSpace p →ₗ[K] (Fin n → K) := LinearMap.pi fun i => test p (x i)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    apply LinearMap.ext
    exact fun z => tangent_test h hx v (fun i => congrFun hv i) z
  simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi

-- Match the updates in ManuscriptPicard.At.
local instance (priority := high) pointDecidableEq (k : ℕ) : DecidableEq (Fin k) :=
  fun a b => Classical.propDecidable (a = b)

omit [CharP R 2] [CharP K 2] in
theorem tangent_lower [Algebra.FiniteType K R] (w : poly K (Fin n) R)
    (hx : p (w.val x) ≠ 0) : n ≤ finrank K (tangentSpace p) := by
  let := finite_tangent p
  have J := poly_at w p
  let u := fun i => J.part x i
  have hi : ∀ i, ∃ f : tangentSpace p →ₗ[K] K, ∀ j,
      f (u j) = if i = j then 1 else 0 := by
    intro i
    refine ⟨(p (w.val x))⁻¹ • test p (x i),fun j => ?_⟩
    change (p (w.val x))⁻¹ * (J.part x j).val (x i) = _
    by_cases hij : i = j
    · subst j
      have he : (J.part x i).val (x i) = p (w.val x) := by
        dsimp only [At.part,LinearMap.coe_mk,AddHom.coe_mk]
        rw [Function.update_eq_self]
      rw [he,inv_mul_cancel₀ hx,ite_eq_left rfl]
    have he : (J.part x j).val (x i) = 0 := J.repeat' x j i (Ne.symm hij)
    rw [he,mul_zero,ite_eq_right hij]
  simpa only [Fintype.card_fin] using (PhaseTwo.ManuscriptOrbit.Smooth.lower_aux u hi).1

theorem tangent_dim [IsAlgClosed K] [Algebra.FiniteType K R] (hc : FLinear 1 C)
    (h : Order (squared C) n) (hx : p (symbol (squared C) n x) ≠ 0) :
    finrank K (tangentSpace p) = n :=
  le_antisymm (tangent_upper h hx) (tangent_lower (vector K (squared_linear hc) h) hx)

#print axioms CanonicalOrbit.Commutator.tangent_dim

end
end CanonicalOrbit.Commutator
