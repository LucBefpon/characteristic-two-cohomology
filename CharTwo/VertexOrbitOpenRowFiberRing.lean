import CharTwo.VertexOrbitOpenRowFiber
import CharTwo.DegreeChain
import CharTwo.VertexOrbitOpenFiberLength

/-!
# Concrete affine presentation of the pointed quotient fibre
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open OrbitOpen
variable {K A B C S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)


abbrev quotientFiberRing := fiberRing h.upper y

abbrev quotientFiberPull := fiberQuot h.upper y

theorem quotientFiberPull_surjective : Function.Surjective h.quotientFiberPull :=
  fiberQuot_surjective h.upper y

theorem quotientFiberPull_apply (b : B) :
    h.quotientFiberPull (h.upper b) = algebraMap K h.quotientFiberRing (y b) :=
  fiberQuot_apply _ _ b

def quotientFiberAug : h.quotientFiberRing →ₐ[K] K :=
  ((fiberCartesian h.upper y).fiberPoints K).symm
    ⟨Y.coverPoint y,AlgHom.ext (h.cover_augmentation)⟩

theorem quotientFiberAug_comp :
    h.quotientFiberAug.comp h.quotientFiberPull = Y.coverPoint y :=
  congrArg Subtype.val (((fiberCartesian h.upper y).fiberPoints K).apply_symm_apply
    ⟨Y.coverPoint y,AlgHom.ext (h.cover_augmentation)⟩)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    [Algebra.FiniteType K B]

def quotientFiberSpec (S : Type) [CommRing S] [Algebra K S] :
    (h.quotientFiberRing →ₐ[K] S) ≃ (h.quotientFiber red).obj S :=
  ((fiberCartesian h.upper y).fiberPoints S).trans (h.quotientFiberEquiv red S).symm

theorem quotientFiberSpec_natural (p : h.quotientFiberRing →ₐ[K] S) (u : S →ₐ[K] T) :
    h.quotientFiberSpec red T (u.comp p) =
      (h.quotientFiber red).map u (h.quotientFiberSpec red S p) := rfl

theorem quotientFiberSpec_origin :
    h.quotientFiberSpec red S ((Algebra.ofId K S).comp h.quotientFiberAug) =
      fiberPoint (h.quotient_commutes red) S := by
  apply Subtype.ext
  apply Subtype.ext
  change (Algebra.ofId K S).comp (h.quotientFiberAug.comp h.quotientFiberPull) =
    (1 : G.Point S).eval.comp (Y.reducedRight y).val
  rw [h.quotientFiberAug_comp,←map_one (Point.extend (Algebra.ofId K S))]
  rfl

include red in
theorem quotientFiber_degree_le {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    2^e ≤ Module.finrank K h.quotientFiberRing := by
  let := h.domain
  let := red.domain
  let := h.bounds.domain
  rw [←h.upper_degree red.smooth hr]
  exact degree_le_fiber h.upper y (h.finite_upper red.smooth) h.upper_injective

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
