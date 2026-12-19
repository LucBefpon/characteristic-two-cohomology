import CharTwo.VertexOrbitOpenRow

/-!
# Scheme fibres of the comparison map in an orbit row

Identity coset, pointed fibre, and projection after the fppf pullback.
On arbitrary tests the fibre is also the literal affine fibre of
Spec R → Spec B at y. Only the lower open condition is needed here,
since the upper open is its full inverse image.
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

abbrev affineFiberPoints (S : Type) [CommRing S] [Algebra K S] :=
  {p : Y.reducedRight y →ₐ[K] S // p.comp h.upper = (Algebra.ofId K S).comp y}

theorem lower_unit : ((h.lowerProjection red).app (1 : G.Point S)).val =
    (Algebra.ofId K S).comp y := by
  have e : (1 : G.Point S) = Point.extend (Algebra.ofId K S) (1 : G.Point K) := (map_one _).symm
  rw [e]
  have he : G.ε.comp (Y.orbitAt y) = y := AlgHom.ext (Y.orbit_counit y)
  exact congrArg (fun p => (Algebra.ofId K S).comp p) he

variable [Algebra.FiniteType K B]

abbrev quotientFiber := fiber (h.quotientMap red) (h.lowerProjection red)

def fiberOver : Morphism (groupFunctor (Y.schemeStabilizer y).scheme) (h.quotientFiber red) :=
  toFiber (h.lower_quotient red) (h.quotient_commutes red)

theorem scheme_fiber :
    Homogeneous (inside (Y.schemeStabilizer y)
      ((Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y))) (h.fiberOver red) :=
  fiber_quotient (h.lower_quotient red) (h.upper_quotient red) (h.quotient_commutes red)

def quotientFiberEquiv (S : Type) [CommRing S] [Algebra K S] :
    (h.quotientFiber red).obj S ≃ h.affineFiberPoints S where
  toFun x := ⟨x.val.val,(h.quotient_app red x.val).symm.trans
    ((congrArg Subtype.val x.property).trans (h.lower_unit red))⟩
  invFun p := by
    have he : p.val.comp h.upper = ((h.lowerProjection red).app (1 : G.Point S)).val :=
      p.property.trans (h.lower_unit red).symm
    have hp : Covers p.val (charts (Y.reducedRight y).val) :=
      (h.quotient_preimage red p.val).mp (by
        rw [he]
        exact ((h.lowerProjection red).app (1 : G.Point S)).property)
    exact ⟨⟨p.val,hp⟩,Subtype.ext he⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem quotientFiber_natural (u : S →ₐ[K] T) (x : (h.quotientFiber red).obj S) :
    (h.quotientFiberEquiv red T ((h.quotientFiber red).map u x)).val =
      u.comp (h.quotientFiberEquiv red S x).val := rfl

theorem quotientFiber_origin :
    (h.quotientFiberEquiv red K (fiberPoint (h.quotient_commutes red) K)).val = Y.coverPoint y :=
  rfl

def quotientProduct (S : Type) [CommRing S] [Algebra K S] :
    G.Point S × (h.quotientFiber red).obj S ≃
      baseChange (h.lowerProjection red) (h.quotientMap red) S :=
  trivialization (h.lower_quotient red) (h.upper_quotient red) (h.quotient_commutes red) S

theorem quotientProduct_natural (u : S →ₐ[K] T) (x : G.Point S × (h.quotientFiber red).obj S) :
    changeMap u (h.quotientProduct red S x) =
      h.quotientProduct red T (Point.extend u x.1,(h.quotientFiber red).map u x.2) :=
  trivialization_natural _ _ _ _ _

theorem quotientProduct_over (x : G.Point S × (h.quotientFiber red).obj S) :
    (h.quotientProduct red S x).val.1 = x.1 := rfl

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
