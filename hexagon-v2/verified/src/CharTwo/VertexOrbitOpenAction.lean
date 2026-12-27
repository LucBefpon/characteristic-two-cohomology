import CharTwo.VertexOrbitOpenFiber

/-!
# Descent of left multiplication to a homogeneous quotient

The descended action commutes with arbitrary base change and with
every map of pointed quotients compatible with the projections from G.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} {C J : G.SubgroupEquations} {P Q R : Target K}

abbrev product (P Q : Target K) : Target K where
  obj S _ _ := P.obj S × Q.obj S
  map u x := (P.map u x.1,Q.map u x.2)
  id x := Prod.ext (P.id x.1) (Q.id x.2)
  comp v u x := Prod.ext (P.comp v u x.1) (Q.comp v u x.2)
  descent := by
    intro S T _ _ _ _ u hu x h
    obtain ⟨p,hp,_⟩ := P.descent u hu x.1 (fun a b he => congrArg Prod.fst (h a b he))
    obtain ⟨q,hq,_⟩ := Q.descent u hu x.2 (fun a b he => congrArg Prod.snd (h a b he))
    refine ⟨(p,q),Prod.ext hp hq,fun z hz => Prod.ext ?_ ?_⟩
    · exact P.injective u hu ((congrArg Prod.fst hz).trans hp.symm)
    exact Q.injective u hu ((congrArg Prod.snd hz).trans hq.symm)

def Morphism.withLeft (R : Target K) (m : Morphism P Q) :
    Morphism (product R P) (product R Q) where
  app x := (x.1,m.app x.2)
  nat u x := Prod.ext rfl (m.nat u x.2)

theorem Covered.withLeft (R : Target K) {m : Morphism P Q} (h : Covered m) :
    Covered (m.withLeft R) := by
  intro S _ _ q
  obtain ⟨T,_,_,u,x,hu,hx,hc⟩ := h q.2
  refine ⟨T,_,_,u,(R.map u q.1,x),hu,Prod.ext rfl hx,?_⟩
  intro W _ _ l z he
  obtain ⟨f,⟨hf,ht⟩,hf'⟩ := hc l z.2 (congrArg Prod.snd he)
  refine ⟨f,⟨hf,Prod.ext ?_ ht⟩,fun g hg => hf' g ⟨hg.1,congrArg Prod.snd hg.2⟩⟩
  exact (R.comp f u q.1).symm.trans (hf ▸ congrArg Prod.fst he)

variable {m : Morphism (groupFunctor G) P} {n : Morphism (groupFunctor G) Q}
    {π : Morphism Q P}

def multiply (m : Morphism (groupFunctor G) P) :
    Morphism (product (groupFunctor G) (groupFunctor G)) P where
  app x := m.app (x.1 * x.2)
  nat u x := (m.nat u _).trans (congrArg (fun a => m.app a) (map_mul (Point.extend u) x.1 x.2))

namespace Homogeneous
variable (h : Homogeneous C m)
include h

theorem action_exists :
    ∃! a : Morphism (product (groupFunctor G) P) P,
      a.comp (m.withLeft (groupFunctor G)) = multiply m := by
  apply Covered.quotient (Covered.withLeft _ h.cover)
  rintro S _ _ ⟨g,x⟩ ⟨j,y⟩ e
  have he : g = j := congrArg Prod.fst e
  subst j
  apply (h.fibers (g*x) (g*y)).mpr
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact (h.fibers x y).mp (congrArg Prod.snd e)

def act (g : G.Point S) (p : P.obj S) := h.action_exists.choose.app (g,p)

theorem act_nat (u : S →ₐ[K] T) (g : G.Point S) (p : P.obj S) :
    P.map u (h.act g p) = h.act (Point.extend u g) (P.map u p) :=
  h.action_exists.choose.nat u (g,p)

theorem act_map (g x : G.Point S) : h.act g (m.app x) = m.app (g*x) :=
  congrArg (fun a : Morphism (product (groupFunctor G) (groupFunctor G)) P =>
    a.app (g,x)) h.action_exists.choose_spec.1

theorem act_one (p : P.obj S) : h.act (1 : G.Point S) p = p := by
  obtain ⟨T,_,_,u,x,hu,hx,_⟩ := h.cover p
  apply P.injective u hu
  rw [h.act_nat,map_one,hx,h.act_map,one_mul]

theorem act_mul (g j : G.Point S) (p : P.obj S) :
    h.act (g*j) p = h.act g (h.act j p) := by
  obtain ⟨T,_,_,u,x,hu,hx,_⟩ := h.cover p
  apply P.injective u hu
  rw [h.act_nat,h.act_nat,h.act_nat,hx,map_mul,h.act_map,h.act_map,h.act_map,mul_assoc]

theorem act_compared (hn : Homogeneous J n) (e : π.comp n = m) (g : G.Point S) (q : Q.obj S) :
    π.app (hn.act g q) = h.act g (π.app q) := by
  obtain ⟨T,_,_,u,x,hu,hx,_⟩ := hn.cover q
  apply P.injective u hu
  rw [π.nat,h.act_nat,π.nat,hn.act_nat,hx,hn.act_map,compared e,compared e,h.act_map]

end Homogeneous

end
end CharTwo.OrbitOpen
