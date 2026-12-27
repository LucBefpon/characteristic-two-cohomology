import PhaseTwo.LineRingRay

/-! # Geometric fibers of a family of paired polynomial lines -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive)
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]

theorem field_ray (x : Null (G.extendField L)) (b : G.Cone) :
    ray (LineFamily.vectors red L x) b = LineField.ray x (G.scalarCone L red.smooth b) := by
  let := (Geometric.reductions (R := L) red).1
  let j := G.scalarCone_extends L red.smooth
  have e : CAlgHom.comp (LineFamily.vectors red L x) =
      j.point ((Algebra.ofId L L[X]).comp (LineField.atNull x)) := by
    apply AlgHom.ext
    intro a
    rfl
  rw [ray_reduced,e,← LineField.scale_base red L]
  rfl

theorem field_vector (x : Null (G.extendField L)) (a : A) :
    G.vector ((LineFamily.vectors red L x).comp G.polyD.restrict) a =
      x.val.val.lin ((1:L) ⊗ₜ[K] a) := by
  let := (Geometric.reductions (R := L) red).1
  rw [← LineField.atNull_vector]
  exact (G.scalarCone_vector L red.smooth (LineField.atNull x) a).symm

variable {p : G.Cone →ₐ[K] R} {q : G.Involutions →ₐ[K] R[X]}
variable (v : R →ₐ[K] L) {x : Null (G.extendField L)} (hx : v.comp p = LineFamily.vectors red L x)
variable {φ : (additiveLine L).Hom (G.extendField L)}
  (hφ : LineField.Canonical (red.extendField L) x φ)

include hx hφ in
theorem field_pull (h : Paired red (ray p) q) (a : A) :
    (q (Inversion.restrict G.σ a)).map v.toRingHom = φ.pull ((1:L) ⊗ₜ[K] a) := by
  apply sq_injective L
  let b := Inversion.restrict G.σ a
  have he : ((ray p) (forward red b)).map v.toRingHom =
      LineField.ray x (forward (red.extendField L) (G.scalarI L b)) := by
    change ((mapAlgHom v).comp (ray p)) _ = _
    rw [ray_map,hx,field_ray,forward_field]
  rw [← Polynomial.map_pow,← h.forward_eq,he,Paired.forward_eq hφ]
  unfold b
  rw [G.scalarI_restrict,LineField.path_restrict]
  rfl

theorem velocity [IsReduced R] (h : Paired red (ray p) q) (a : A) :
    (q (Inversion.restrict G.σ a)).coeff 1 = G.vector (p.comp G.polyD.restrict) a := by
  apply detects (K := K)
  intro D _ _ _ _ w
  obtain ⟨z,hz⟩ := (LineFamily.vectors red D).surjective (w.comp p)
  obtain ⟨ψ,hψ,_⟩ := LineField.canonical_closed (red.extendField D) z
  change w.toRingHom _ = G.vector ((w.comp p).comp G.polyD.restrict) a
  rw [← coeff_map,field_pull red w hz.symm hψ h,LineField.linear_term _ _ hψ,
    ← hz,field_vector]

end
end PhaseTwo.LineRing
