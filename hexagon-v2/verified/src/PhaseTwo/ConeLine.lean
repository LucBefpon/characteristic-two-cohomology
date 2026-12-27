import PhaseTwo.ConeChange

/-!
# Extending a homogeneous map by a variable of degree one
-/
namespace PhaseTwo.Cone
noncomputable section
open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}
open Polynomial

variable {u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)}

def extend (u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)) :
    Tangent (RingHom.ker (line x)) →ₐ[K] Tangent (RingHom.ker (line y)) :=
  (lineMap y).comp ((Polynomial.mapAlgHom u).comp (line_graded x).toAlgHom)

theorem extend_map (u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y))
    (p : Polynomial (Tangent (RingHom.ker x))) :
    extend u (lineMap x p) = lineMap y (p.map u.toRingHom) := by
  change lineMap y (Polynomial.map u.toRingHom
    (line_graded x ((line_graded x).symm p))) = _
  rw [AlgEquiv.apply_symm_apply]

theorem extend_X (u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)) :
    extend u (lineSymbol x) = lineSymbol y := by
  rw [← lineMap_X,extend_map,map_X,lineMap_X]

theorem extend_C (u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)) (a) :
    extend u (embedConstant x a) = embedConstant y (u a) := by
  rw [← lineMap_C,extend_map,map_C,lineMap_C]
  rfl

theorem embed_piece {q : ℕ} {a : Tangent (RingHom.ker y)} (h : a ∈ piece K (RingHom.ker y) q) :
    embedConstant y a ∈ piece K (RingHom.ker (line y)) q := by
  obtain ⟨b,hb,rfl⟩ := mem_piece.mp h
  exact mem_piece.mpr ⟨_,_,(gradedArrow_term (line_const y) hb).symm⟩

theorem Preserves.extend (h : Preserves u) : Preserves (Cone.extend u) := by
  intro q a ha
  obtain ⟨p,hp,rfl⟩ := mem_piece.mp ha
  clear ha
  induction q generalizing p with
  | zero =>
    have h₀ : p.coeff 0 ∈ adic (RingHom.ker x) 0 := Symbol.mem_zero _ _
    have he : embedConstant x (term _ 0 _ h₀) = term (adic (RingHom.ker (line x))) 0 p hp := by
      rw [embedConstant,gradedArrow_term,term_eq_iff,adic,pow_one,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact line_C x _
    rw [← he,extend_C]
    exact embed_piece (h (mem_piece.mpr ⟨_,_,rfl⟩))
  | succ q ih =>
    have h₀ := line_order_const hp
    have hd := line_order_div hp
    have he : term (adic (RingHom.ker (line x))) q _ hd * lineSymbol x +
        embedConstant x (term (adic (RingHom.ker x)) (q+1) _ h₀) =
          term (adic (RingHom.ker (line x))) (q+1) p hp := by
      rw [lineSymbol,term_mul,embedConstant,gradedArrow_term,term_add]
      exact term_congr _ (divX_mul_X_add p)
    rw [← he,_root_.map_add,_root_.map_mul,extend_X,extend_C]
    exact Submodule.add_mem _ (mul_piece (ih _ hd) (lineSymbol_piece y))
      (embed_piece (h (mem_piece.mpr ⟨_,_,rfl⟩)))

end
end PhaseTwo.Cone
