import CharTwo.VertexOrbitOpenPrincipal
import CharTwo.VertexOrbitOpenGlobal
import CharTwo.CoverStabilizer

/-!
# The two quotient schemes of an orbit row

The lower orbit is an explicit open in Spec B. The upper orbit is
an explicit open in Spec R for R = K[G]^J. They represent G/C and
G/J by the homogeneous quotient theorem, and Spec of the inclusion
B → R restricts to the canonical comparison.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A}

def parameter (G : AffineGroup K A) {i : B →ₐ[K] A} (h : Covers i (charts i)) :
    Morphism (groupFunctor G) (represented K (charts i)) where
  app x := ⟨x.eval.comp i,h.comp x.eval⟩
  nat _ _ := rfl

theorem parameter_quotient [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    {i : B →ₐ[K] A} (e : X.orbitAt y = i) (hi : Function.Injective i)
    (h : Covers i (charts i)) :
    Homogeneous (X.schemeStabilizer y) (parameter G h) := by
  subst i
  exact homogeneous X y hi h

end
end CharTwo.OrbitOpen

namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open OrbitOpen
variable {K A B C S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

abbrev lowerOpen := represented K (charts (Y.orbitAt y))

abbrev upperOpen := represented K (charts (Y.reducedRight y).val)

section

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem upper_charts : Covers (Y.reducedRight y).val (charts (Y.reducedRight y).val) := by
  rw [←Y.cover_orbit y red.smooth]
  exact orbit_cover _ _ red (by rw [Y.cover_orbit y red.smooth];exact Subtype.val_injective)

def upperProjection : Morphism (groupFunctor G) (Y.upperOpen y) :=
  parameter G (Y.upper_charts y red)

end

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

include h red in
theorem lower_charts : Covers (Y.orbitAt y) (charts (Y.orbitAt y)) :=
  orbit_cover Y y red h.locus_embedding

def lowerProjection : Morphism (groupFunctor G) (Y.lowerOpen y) :=
  parameter G (h.lower_charts red)

variable [Algebra.FiniteType K B]

theorem lower_quotient :
    Homogeneous (Y.schemeStabilizer y) (h.lowerProjection red) := by
  let := red.domain
  exact parameter_quotient Y y rfl h.locus_embedding _

include h in
theorem upper_quotient :
    Homogeneous ((Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y))
      (Y.upperProjection y red) := by
  let := red.domain
  let := h.right_finiteType red.smooth
  exact parameter_quotient _ _ (Y.cover_orbit y red.smooth) Subtype.val_injective _

def quotientMap : Morphism (Y.upperOpen y) (Y.lowerOpen y) :=
  letI := red.domain
  letI := h.right_finiteType red.smooth
  OrbitOpen.comparison (i := Y.orbitAt y) (j := (Y.reducedRight y).val)
    (σ := h.upper) rfl (h.lower_charts red) Subtype.val_injective (Y.upper_charts y red)

theorem quotient_commutes :
    (h.quotientMap red).comp (Y.upperProjection y red) = h.lowerProjection red :=
  Morphism.ext fun _ => rfl

theorem quotient_app (p : (Y.upperOpen y).obj S) :
    ((h.quotientMap red).app p).val = p.val.comp h.upper := rfl

include red in
theorem quotient_preimage (p : Y.reducedRight y →ₐ[K] S) :
    Covers (p.comp h.upper) (charts (Y.orbitAt y)) ↔ Covers p (charts (Y.reducedRight y).val) := by
  let := red.domain
  let := h.right_finiteType red.smooth
  exact covers_triangle (i := Y.orbitAt y) (j := (Y.reducedRight y).val)
    (σ := h.upper) rfl (h.upper_squares red.smooth) h.locus_embedding
    (h.lower_charts red) Subtype.val_injective (Y.upper_charts y red) p

def quotientFunctions : global (Y.upperOpen y) ≃ₐ[K] Y.reducedRight y :=
  letI := red.domain
  reducedGlobal Y y (h.upper_quotient red) (h.cover_stabilizer_ideal red.smooth)

theorem quotientFunctions_inverse :
    (h.quotientFunctions red).symm.toAlgHom =
      restrictGlobal K (charts (Y.reducedRight y).val) := by
  let := red.domain
  exact restricted_inverse Y y (h.upper_quotient red) (h.cover_stabilizer_ideal red.smooth) rfl

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
