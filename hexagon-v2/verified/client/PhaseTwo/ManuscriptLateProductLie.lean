import PhaseTwo.ManuscriptLateProductGroup
import CharTwo.VertexMatrixConeLie

/-! # Theorem 12.6, the restricted square scheme of a direct product -/
namespace PhaseTwo.ManuscriptLate.Product
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] (G : AffineGroup K A) (H : AffineGroup K B)

theorem derivative_ext {u v : A ⊗[K] B →ₗ[K] R}
    (hu : DerivesAt (1 : (prodGroup G H).Point R) u)
    (hv : DerivesAt (1 : (prodGroup G H).Point R) v)
    (ha : u.comp (fstHom G H).pull.toLinearMap = v.comp (fstHom G H).pull.toLinearMap)
    (hb : u.comp (sndHom G H).pull.toLinearMap = v.comp (sndHom G H).pull.toLinearMap) :
    u = v := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b =>
    have h : a ⊗ₜ[K] b = (fstHom G H).pull a * (sndHom G H).pull b := by
      change _ = (a ⊗ₜ[K] (1 : B)) * ((1 : A) ⊗ₜ[K] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    have h₁ : u ((fstHom G H).pull a) = v ((fstHom G H).pull a) := LinearMap.congr_fun ha a
    have h₂ : u ((sndHom G H).pull b) = v ((sndHom G H).pull b) := LinearMap.congr_fun hb b
    rw [h,hu,hv,h₁,h₂]

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
attribute [local instance] tensor_finiteType

private theorem get_component {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    [Algebra.FiniteType K C] [Algebra.FiniteType K D]
    {P : AffineGroup K C} {Q : AffineGroup K D} (f : P.Hom Q)
    (x : P.Point (Trunc R 2)) (hx : Point.extend (DualTest.origin K R) x = 1)
    (a : Q.Q →ₐ[K] R) (ha : f.point x = DualTest.point (Q.vector_derives a)) :
    (P.ofVector ((DualTest.slope K R).comp x.eval.toLinearMap)).comp f.pullQ = a := by
  have hd := slope_derives x
  rw [hx] at hd
  apply Q.vector_injective
  rw [f.vector_pull,P.vector_ofVector hd]
  change (DualTest.slope K R).comp (f.point x).eval.toLinearMap = _
  rw [ha,point_slope]

theorem tangent_pair : Pairing (fstHom G H).pullQ (sndHom G H).pullQ := by
  intro S _ _ a b
  obtain ⟨x,hx⟩ := (points G H (Trunc S 2)).surjective
    (DualTest.point (G.vector_derives a),DualTest.point (H.vector_derives b))
  have ha : (fstHom G H).point x = DualTest.point (G.vector_derives a) := congrArg Prod.fst hx
  have hb : (sndHom G H).point x = DualTest.point (H.vector_derives b) := congrArg Prod.snd hx
  have ho : Point.extend (DualTest.origin K S) x = 1 := by
    apply point_ext G H
    · rw [CoverCommutator.extend_point,ha,point_origin,map_one]
    rw [CoverCommutator.extend_point,hb,point_origin,map_one]
  let p := (prodGroup G H).ofVector ((DualTest.slope K S).comp x.eval.toLinearMap)
  have h₁ := get_component _ x ho a ha
  have h₂ := get_component _ x ho b hb
  refine ⟨p,⟨h₁,h₂⟩,?_⟩
  rintro q ⟨ha',hb'⟩
  apply (prodGroup G H).vector_injective
  apply derivative_ext G H ((prodGroup G H).vector_derives q) ((prodGroup G H).vector_derives p)
  · rw [← Hom.vector_pull,← Hom.vector_pull,ha',h₁]
  rw [← Hom.vector_pull,← Hom.vector_pull,hb',h₂]

private theorem restrict_square {P : AffineGroup K A} {Q : AffineGroup K B}
    (f : P.Hom Q) (p : P.Q →ₐ[K] R) :
    (P.conv (P.vector p) (P.vector p)).comp f.pull.toLinearMap =
      Q.conv (Q.vector (p.comp f.pullQ)) (Q.vector (p.comp f.pullQ)) := by
  apply LinearMap.ext
  intro a
  change P.conv (P.vector p) (P.vector p) (f.pull a) = _
  rw [← P.vector_square,← Q.vector_square,AlgHom.comp_apply,← f.pullQ_d,f.pullQ_linearJet]

theorem lie_test (p : (prodGroup G H).Q →ₐ[K] R) :
    (prodGroup G H).polyD.equations ≤ RingHom.ker p ↔
      G.polyD.equations ≤ RingHom.ker (p.comp (fstHom G H).pullQ) ∧
      H.polyD.equations ≤ RingHom.ker (p.comp (sndHom G H).pullQ) := by
  rw [vector_equations,vector_equations,vector_equations,
    ← restrict_square (fstHom G H),← restrict_square (sndHom G H)]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  rintro ⟨h₁,h₂⟩
  exact derivative_ext G H ((prodGroup G H).vector_derives p).restricted_square
    ((prodGroup G H).tangentVectors R).zero_mem h₁ h₂

theorem lie_reduced_iff [IsAlgClosed K] :
    IsReduced ((prodGroup G H).Q ⧸ (prodGroup G H).polyD.equations) ↔
      IsReduced (G.Q ⧸ G.polyD.equations) ∧ IsReduced (H.Q ⧸ H.polyD.equations) := by
  obtain ⟨u,v,hp⟩ := quotient_pair (tangent_pair G H) (fun p => lie_test G H p)
  let P := prodGroup G H
  let z := P.ofVector (0 : A ⊗[K] B →ₗ[K] K)
  have hz : P.polyD.equations ≤ RingHom.ker z := by
    rw [P.vector_equations,P.vector_ofVector (P.tangentVectors K).zero_mem]
    apply LinearMap.ext
    intro a
    simp
  exact pair_reduced hp (Ideal.Quotient.liftₐ _ z (fun _ h => hz h))

end
end PhaseTwo.ManuscriptLate.Product
