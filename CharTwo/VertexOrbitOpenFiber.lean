import CharTwo.VertexOrbitOpenQuotient

/-!
# The pointed fibre between homogeneous quotients

For G → G/J → G/C, the fibre over the identity coset is represented
as C/J. There are no normality requirements. All equations here are
tested against arbitrary K-algebras.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} {C J : G.SubgroupEquations} {P Q : Target K}

theorem Target.injective (P : Target K) (u : S →ₐ[K] T) (hu : Fppf u.toRingHom) :
    Function.Injective (P.map u) := by
  intro x y e
  have h := P.descent u hu (P.map u y) (fun a b he => by rw [←P.comp,←P.comp,he])
  exact h.unique e rfl

/-- J regarded as a subgroup of C via the inclusion into G. -/
def inside (C J : G.SubgroupEquations) : C.scheme.SubgroupEquations where
  ideal := J.ideal.map C.π.toRingHom
  points S _ _ := (J.points S).comap C.incl.point
  test S _ _ x := by
    rw [Ideal.map_le_iff_le_comap]
    exact J.test S (C.incl.point x)

variable {m : Morphism (groupFunctor G) P} {n : Morphism (groupFunctor G) Q}
    {π : Morphism Q P}

theorem unit_map (m : Morphism (groupFunctor G) P) (u : S →ₐ[K] T) :
    P.map u (m.app (1 : G.Point S)) = m.app (1 : G.Point T) := by
  rw [m.nat]
  exact congrArg (fun g => m.app g) (map_one (Point.extend u))

abbrev fiber (π : Morphism Q P) (m : Morphism (groupFunctor G) P) : Target K where
  obj S _ _ := {q : Q.obj S // π.app q = m.app (1 : G.Point S)}
  map u x := ⟨Q.map u x.val,by rw [←π.nat,x.property,unit_map]⟩
  id q := Subtype.ext (Q.id q.val)
  comp v u q := Subtype.ext (Q.comp v u q.val)
  descent := by
    intro S T _ _ _ _ u hu x h
    obtain ⟨p,hp,hq⟩ := Q.descent u hu x.val (fun a b he => congrArg Subtype.val (h a b he))
    have eq : π.app p = m.app (1 : G.Point S) := by
      apply P.injective u hu
      rw [π.nat,hp,x.property,unit_map]
    exact ⟨⟨p,eq⟩,Subtype.ext hp,fun q hq' => Subtype.ext (hq q.val (congrArg Subtype.val hq'))⟩

def fiberPoint (e : π.comp n = m) (S : Type) [CommRing S] [Algebra K S] :
    (fiber π m).obj S :=
  ⟨n.app (1 : G.Point S),congrArg (fun a : Morphism (groupFunctor G) P => a.app (1 : G.Point S)) e⟩

theorem compared (e : π.comp n = m) (g : G.Point S) : π.app (n.app g) = m.app g :=
  congrArg (fun a : Morphism (groupFunctor G) P => a.app g) e

theorem Homogeneous.mem (hm : Homogeneous C m) (g : G.Point S) :
    m.app g = m.app (1 : G.Point S) ↔ g ∈ C.points S := by
  rw [eq_comm,hm.fibers,inv_one,one_mul]

theorem Homogeneous.subgroup (hm : Homogeneous C m) (hn : Homogeneous J n)
    (e : π.comp n = m) : J.points S ≤ C.points S := by
  intro j hj
  rw [←hm.mem,←compared e,←compared e,(hn.mem j).mpr hj]

theorem Homogeneous.subgroup_image (hm : Homogeneous C m) (hn : Homogeneous J n)
    (e : π.comp n = m) :
    ((inside C J).points S).map C.incl.point = J.points S := by
  change ((J.points S).comap C.incl.point).map C.incl.point = J.points S
  rw [Subgroup.map_comap_eq,C.range,inf_eq_right.mpr (hm.subgroup hn e)]

def toFiber (hm : Homogeneous C m) (e : π.comp n = m) :
    Morphism (groupFunctor C.scheme) (fiber π m) where
  app x := ⟨n.app (C.incl.point x),by
    rw [compared e,hm.mem,←C.range]
    exact ⟨x,rfl⟩⟩
  nat u x := Subtype.ext (n.nat u (C.incl.point x))

theorem toFiber_unit (hm : Homogeneous C m) (e : π.comp n = m) :
    (toFiber hm e).app (1 : C.scheme.Point S) = fiberPoint e S :=
  Subtype.ext (congrArg (fun g => n.app g) (map_one C.incl.point))

theorem fiber_quotient (hm : Homogeneous C m) (hn : Homogeneous J n)
    (e : π.comp n = m) : Homogeneous (inside C J) (toFiber hm e) := by
  constructor
  · intro S _ _ q
    obtain ⟨T,_,_,u,x,hu,hx,hc⟩ := hn.cover q.val
    have h : x ∈ (C.incl.point (R := T)).range := by
      rw [C.range,←hm.mem,←compared e,←hx,←π.nat,q.property,unit_map]
    obtain ⟨t,rfl⟩ := h
    refine ⟨T,_,_,u,t,hu,Subtype.ext hx,?_⟩
    intro W _ _ l z hz
    obtain ⟨f,⟨hl,he⟩,hf⟩ := hc l (C.incl.point z) (congrArg Subtype.val hz)
    exact ⟨f,⟨hl,C.immersion.injective he⟩,
      fun g hg => hf g ⟨hg.1,congrArg (fun a : C.scheme.Point W => C.incl.point a) hg.2⟩⟩
  intro S _ _ x z
  change _ ↔ C.incl.point (x⁻¹*z) ∈ J.points S
  rw [map_mul,map_inv,←hn.fibers]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end
end CharTwo.OrbitOpen
