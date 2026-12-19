import CharTwo.VertexOrbitOpenRowFiberRing
import CharTwo.BarTruncated

/-!
# The pointed fibre C/J, with no length hypothesis

The lower bound by the field degree and the bound by the tangent
dimension coincide. Each row therefore has the specified pointed
truncated polynomial fibre. The equivalence on arbitrary tests is
natural and carries the identity coset to the zero tuple.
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
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    [Algebra.FiniteType K B] {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D)

include red hr in
theorem quotientFiber_model :
    Module.finrank K h.quotientFiberRing = 2 ^ e ∧
      ∃ u : Truncated.Model K e ≃ₐ[K] h.quotientFiberRing,
        h.quotientFiberAug.comp u.toAlgHom = Truncated.origin K e := by
  let := red.domain
  exact h.fiber_classify_of_lower red.smooth hr h.quotientFiberPull h.quotientFiberAug
    h.quotientFiberPull_surjective h.quotientFiberPull_apply h.quotientFiberAug_comp
    (h.quotientFiber_degree_le red hr)

def quotientFiberTuples (S : Type) [CommRing S] [Algebra K S] :
    (h.quotientFiber red).obj S ≃ Truncated.Tuple S e :=
  (h.quotientFiberSpec red S).symm.trans (Truncated.fiberPoints
    (h.quotientFiber_model red hr).2.choose S)

theorem quotientFiberTuples_natural (p : S →ₐ[K] T) (x : (h.quotientFiber red).obj S) :
    h.quotientFiberTuples red hr T ((h.quotientFiber red).map p x) =
      Truncated.mapTuple p (h.quotientFiberTuples red hr S x) := by
  obtain ⟨z,rfl⟩ := (h.quotientFiberSpec red S).surjective x
  rw [←h.quotientFiberSpec_natural]
  simp only [quotientFiberTuples,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem quotientFiberTuples_origin :
    h.quotientFiberTuples red hr S (fiberPoint (h.quotient_commutes red) S) =
      Truncated.zeroTuple S e := by
  rw [←h.quotientFiberSpec_origin]
  simp only [quotientFiberTuples,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Truncated.fiberPoints_origin (h.quotientFiber_model red hr).2.choose_spec

include hr in
theorem quotientFiber_reduced [IsReduced S] (x : (h.quotientFiber red).obj S) :
    x = fiberPoint (h.quotient_commutes red) S := by
  apply (h.quotientFiberTuples red hr S).injective
  rw [h.quotientFiberTuples_origin]
  exact Subtype.ext (funext fun i => IsNilpotent.eq_zero ⟨2,
    (h.quotientFiberTuples red hr S x).property i⟩)

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
