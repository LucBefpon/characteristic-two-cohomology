import CharTwo.VertexOrbitOpenAction

/-!
# The product after the cover by G

On arbitrary test rings the pullback of G/J → G/C by G → G/C
is naturally isomorphic, over G, to the projection G × (C/J) → G.
The isomorphism takes (g,z) to (g,gz). The inverse uses g⁻¹.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} {C J : G.SubgroupEquations} {P Q : Target K}
    {m : Morphism (groupFunctor G) P} {n : Morphism (groupFunctor G) Q}
    {π : Morphism Q P}

abbrev baseChange (m : Morphism (groupFunctor G) P) (π : Morphism Q P)
    (S : Type) [CommRing S] [Algebra K S] :=
  {x : G.Point S × Q.obj S // m.app x.1 = π.app x.2}

def changeMap (u : S →ₐ[K] T) (x : baseChange m π S) : baseChange m π T :=
  ⟨(Point.extend u x.val.1,Q.map u x.val.2),
    (m.nat u x.val.1).symm.trans ((congrArg (P.map u) x.property).trans (π.nat u x.val.2))⟩

variable (hm : Homogeneous C m) (hn : Homogeneous J n) (e : π.comp n = m)

def trivialization (S : Type) [CommRing S] [Algebra K S] :
    G.Point S × (fiber π m).obj S ≃ baseChange m π S where
  toFun x := ⟨(x.1,hn.act x.1 x.2.val),by
    change m.app x.1 = π.app (hn.act x.1 x.2.val)
    rw [hm.act_compared hn e,x.2.property,hm.act_map,mul_one]⟩
  invFun x := (x.val.1,⟨hn.act x.val.1⁻¹ x.val.2,by
    rw [hm.act_compared hn e,←x.property,hm.act_map,inv_mul_cancel]⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (by
    change hn.act x.1⁻¹ (hn.act x.1 x.2.val) = x.2.val
    rw [←hn.act_mul,inv_mul_cancel,hn.act_one]))
  right_inv x := Subtype.ext (Prod.ext rfl (by
    change hn.act x.val.1 (hn.act x.val.1⁻¹ x.val.2) = x.val.2
    rw [←hn.act_mul,mul_inv_cancel,hn.act_one]))

theorem trivialization_natural (u : S →ₐ[K] T) (x : G.Point S × (fiber π m).obj S) :
    changeMap u (trivialization hm hn e S x) =
      trivialization hm hn e T (Point.extend u x.1,(fiber π m).map u x.2) :=
  Subtype.ext (Prod.ext rfl (hn.act_nat u x.1 x.2.val))

theorem trivialization_over (x : G.Point S × (fiber π m).obj S) :
    (trivialization hm hn e S x).val.1 = x.1 := rfl

theorem trivialization_point (g : G.Point S) :
    (trivialization hm hn e S (g,fiberPoint e S)).val = (g,n.app g) :=
  Prod.ext rfl ((hn.act_map g 1).trans (congrArg (fun z => n.app z) (mul_one g)))

theorem trivialization_coset (g : G.Point S) (c : C.scheme.Point S) :
    (trivialization hm hn e S (g,(toFiber hm e).app c)).val =
      (g,n.app (g*C.incl.point c)) :=
  Prod.ext rfl (hn.act_map g (C.incl.point c))

end
end CharTwo.OrbitOpen
