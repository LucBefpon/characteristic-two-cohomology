import PhaseTwo.LineFieldGeometric
import PhaseTwo.SquarePairMap

/-! # Functoriality of the integrated lines and of their minimal fields -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K B} (f : H.Hom G) (v : Null H)

def push : Null G := (nullPoints G).symm ((atNull v).comp f.pullN)

theorem at_push : atNull (push f v) = (atNull v).comp f.pullN :=
  (nullPoints G).apply_symm_apply _

theorem vector_pull (R : Type) [CommRing R] [Algebra K R] (p : H.Cone →ₐ[K] R) :
    G.vector ((p.comp f.pullN).comp G.polyD.restrict) =
      (H.vector (p.comp H.polyD.restrict)).comp f.pull.toLinearMap :=
  f.vector_pull (p.comp H.polyD.restrict)

theorem push_val : (push f v).val = f.tangent v.val := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,← atNull_vector,← atNull_vector,at_push]
  exact DFunLike.congr_fun (vector_pull f K (atNull v)) a

theorem scale_push {R : Type} [CommRing R] [Algebra K R] [IsReduced R]
    (p : H.Cone →ₐ[K] R) (t : R) :
    scalePoint (p.comp f.pullN) t = (scalePoint p t).comp f.pullN := by
  apply G.conePoints.injective
  apply Subtype.ext
  change G.vector ((scalePoint _ _).comp G.polyD.restrict) =
    G.vector (((scalePoint p t).comp f.pullN).comp G.polyD.restrict)
  rw [scalePoint_vector,vector_pull,vector_pull,scalePoint_vector]
  rfl

theorem ray_push : ray (push f v) = (ray v).comp f.pullN := by
  rw [ray,at_push,← AlgHom.comp_assoc,scale_push,ray]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem path_comp (φ : (additiveLine K).Hom H) :
    pathPoint (f.comp φ) = (pathPoint φ).comp f.pullI := by
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  rfl

variable {f} {redG : G.Reductive} {redH : H.Reductive}
    (hf : Matches redG redH f)

include hf in
theorem canonical_push {φ : (additiveLine K).Hom H} (h : Canonical redH v φ) :
    Canonical redG (push f v) (f.comp φ) := by
  rw [Canonical,ray_push,path_comp]
  exact Paired.pull h hf

include hf in
theorem exp_push [PerfectRing K 2] :
    (exp redG (push f v)).val = f.point (exp redH v).val := by
  apply Point.ext
  change (points redG K (atNull (push f v))).comp (Inversion.restrict G.σ) = _
  rw [at_push,hf.points_natural]
  rfl

include hf in
theorem field_push : field redG (push f v) ≤ field redH v := by
  apply (minimal _ _ _).mpr
  apply (overfield_squares _ _ _).mpr
  intro b
  rw [ray_push,AlgHom.comp_apply,hf.forward_natural]
  exact (overfield_squares redH v _).mp (over_minimal redH v) _

include hf in
theorem field_push_eq (h : Function.Surjective f.pullI) : field redG (push f v) = field redH v := by
  apply le_antisymm (field_push v hf)
  apply (minimal _ _ _).mpr
  apply (overfield_squares _ _ _).mpr
  intro a
  obtain ⟨b,rfl⟩ := h a
  rw [← hf.forward_natural,← AlgHom.comp_apply,← ray_push]
  exact (overfield_squares _ _ _).mp (over_minimal redG (push f v)) _

end
end PhaseTwo.LineField
