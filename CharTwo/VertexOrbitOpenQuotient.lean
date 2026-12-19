import CharTwo.VertexOrbitOpenUniversal

/-!
# The fppf quotient by the scheme stabilizer

An affine group orbit with dominant orbit map is its represented
open image, as a quotient by the full scheme stabilizer. Invariance
is required on all test algebras. The representation is certified
both by the explicit covering and equivalence relation and by the
unique factorization of all invariant natural transformations.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup

variable {G : AffineGroup K A} {U : G.SubgroupEquations} {Q R : Target K}

structure Homogeneous (U : G.SubgroupEquations) (m : Morphism (groupFunctor G) Q) : Prop where
  cover : Covered m
  fibers : ∀ {S : Type} [CommRing S] [Algebra K S] (g h : G.Point S),
    m.app g = m.app h ↔ g⁻¹*h ∈ U.points S

def Invariant (U : G.SubgroupEquations) (φ : Morphism (groupFunctor G) R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (g j : G.Point S),
    j ∈ U.points S → φ.app (g * j) = φ.app g

theorem Fppf.splits {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {u : L →ₐ[K] T} (hu : Fppf u.toRingHom) :
    ∃ v : T →ₐ[K] L, v.comp u = AlgHom.id K L := by
  let := u.toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun k => (u.commutes k).symm
  let : Algebra.FinitePresentation L T := hu.presentation
  let := hu.injective.nontrivial
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  obtain ⟨v,_⟩ := Vertex.maximal_character L M
  exact ⟨v.restrictScalars K,AlgHom.ext v.commutes⟩

namespace Homogeneous
variable {m : Morphism (groupFunctor G) Q} (h : Homogeneous U m)
include h

theorem invariant : Invariant U m := by
  intro S _ _ g j hj
  symm
  exact (h.fibers g _).mpr (by rw [inv_mul_cancel_left];exact hj)

theorem descends_iff (φ : Morphism (groupFunctor G) R) :
    (∃! ψ : Morphism Q R, ψ.comp m = φ) ↔ Invariant U φ := by
  rw [Covered.descends_iff h.cover]
  constructor
  · intro c S _ _ g j hj
    exact c _ _ (h.invariant g j hj)
  intro c S _ _ g j e
  change G.Point S at g j
  have he := c g (g⁻¹*j) ((h.fibers g j).mp e)
  rw [mul_inv_cancel_left] at he
  exact he.symm

theorem quotient {φ : Morphism (groupFunctor G) R} (hφ : Invariant U φ) :
    ∃! ψ : Morphism Q R, ψ.comp m = φ := (h.descends_iff φ).mpr hφ

theorem geometric {S : Type} [Field S] [Algebra K S] [IsAlgClosed S]
    (q : Q.obj S) :
    ∃ g : G.Point S, m.app g = q := by
  obtain ⟨T,_,_,u,x,hu,hx,_⟩ := h.cover q
  obtain ⟨v,hv⟩ := hu.splits
  exact ⟨Point.extend v x,by rw [←show Q.map v (m.app x) = m.app (Point.extend v x) from
    m.nat v x,←hx,←Q.comp,hv,Q.id]⟩

end Homogeneous

variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

abbrev orbit := represented K (charts (X.orbitAt y))

def projection (h : Covers (X.orbitAt y) (charts (X.orbitAt y))) :
    Morphism (groupFunctor G) (orbit X y) where
  app x := ⟨x.eval.comp (X.orbitAt y),h.comp x.eval⟩
  nat _ _ := rfl

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem homogeneous [IsDomain A] (hi : Function.Injective (X.orbitAt y))
    (h : Covers (X.orbitAt y) (charts (X.orbitAt y))) :
    Homogeneous (X.schemeStabilizer y) (projection X y h) := by
  constructor
  · intro S _ _ q
    obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h q.property
    refine ⟨T,_,_,u,⟨v⟩,hu,Subtype.ext hv.square,?_⟩
    intro W _ _ l z he
    obtain ⟨f,⟨hl,hz⟩,hf⟩ := hv.lift l z.eval (congrArg Subtype.val he)
    exact ⟨f,⟨hl,Point.ext hz⟩,fun g hg => hf g ⟨hg.1,congrArg Point.eval hg.2⟩⟩
  intro S _ _ g j
  exact ⟨fun e => (relation X y g j).mp (congrArg Subtype.val e),
    fun e => Subtype.ext ((relation X y g j).mpr e)⟩

theorem quotient [CharP K 2] [IsAlgClosed K] (red : G.Reductive)
    (hi : Function.Injective (X.orbitAt y)) :
    Homogeneous (X.schemeStabilizer y) (projection X y (orbit_cover X y red hi)) := by
  let := red.domain
  exact homogeneous X y hi _

end
end CharTwo.OrbitOpen
