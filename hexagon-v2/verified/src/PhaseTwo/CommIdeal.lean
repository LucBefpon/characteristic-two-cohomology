import PhaseTwo.DerivedTorus
import CharTwo.SymbolSchemeCommutator
import CharTwo.VertexSubgroupEquations
import CharTwo.ScalarQuotient
import CharTwo.ScalarGroup

/-!
# The ideal of the derived group over a field

We test the abstract commutator subgroup over every coefficient algebra.
This makes sense without a separating set of rational points and gives
the minimal closed subscheme containing all commutators and their products.
-/
namespace PhaseTwo.Commutator
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct commutatorElement
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {R : Type} [CommRing R] [Algebra K R]

theorem sends {D E : Type} [Group D] [Group E] (f : D →* E) {x : D}
    (hx : x ∈ _root_.commutator D) : f x ∈ _root_.commutator E := by
  suffices _root_.commutator D ≤ (_root_.commutator E).comap f from this hx
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  rw [Subgroup.mem_comap,map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

def ideal (G : AffineGroup K A) : Ideal A where
  carrier := {a | ∀ (R : Type) [CommRing R] [Algebra K R],
    ∀ x ∈ _root_.commutator (G.Point R), x.eval a = 0}
  zero_mem' := fun _ _ _ x _ => map_zero x.eval
  add_mem' := by
    intro a b ha hb S _ _ x hx
    rw [map_add,ha S x hx,hb S x hx,add_zero]
  smul_mem' := by
    intro a b hb S _ _ x hx
    rw [smul_eq_mul,map_mul,hb S x hx,mul_zero]

theorem mem {a : A} : a ∈ ideal G ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
    ∀ x ∈ _root_.commutator (G.Point R), x.eval a = 0 := Iff.rfl

theorem hull_range (hs : G.separating) (R : Type) [CommRing R] [Algebra K R] :
    _root_.commutator (G.Point R) ≤
      ((Hull.incl (_root_.commutator (G.Point K))).point (R := R)).range := by
  have h : ((Hull.incl (⊤ : Subgroup (G.Point K))).point (R := R)).range = ⊤ := by
    apply top_unique
    intro x _
    rw [Hull.points]
    intro a ha
    have he : a = 0 := hs fun g => (ha g (Subgroup.mem_top _)).trans (map_zero g.eval).symm
    rw [he,map_zero]
  have h' := Hull.commutator_range (⊤ : Subgroup (G.Point K)) R
  rw [h] at h'
  exact h'

theorem ideal_hull (hs : G.separating) :
    ideal G = Hull.ideal (_root_.commutator (G.Point K)) := by
  ext a
  constructor
  · exact fun ha => mem.mp ha K
  intro ha
  rw [mem]
  intro S _ _ x hx
  exact (Hull.points _ _).mp (hull_range hs S hx) a ha

variable (L : Type) [Field L] [Algebra K L]

def extendPoint (x : G.Point R) : (G.extendField L).Point (L ⊗[K] R) :=
  (G.restrictPoint L _).symm (Point.extend includeRight x)

theorem extend_eval (x : G.Point R) (a : A) :
    (extendPoint L x).eval (Scalar.incl K L A a) = Scalar.incl K L R (x.eval a) :=
  G.restrictPoint_symm_one L (L ⊗[K] R)
    (Point.extend (includeRight : R →ₐ[K] L ⊗[K] R) x) a

theorem ideal_extend (G : AffineGroup K A) :
    (ideal G).map (Scalar.incl K L A) = ideal (G.extendField L) := by
  apply (Scalar.Extends.original K L A).ideal_eq
  · intro a ha
    rw [mem]
    intro S _ _ y hy
    let := ((algebraMap L S).comp (algebraMap K L)).toAlgebra
    let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact mem.mp ha S _ (sends (G.restrictPoint L S).toMonoidHom hy)
  intro b hb u
  rw [mem]
  intro S _ _ x hx
  have h : extendPoint L x ∈ _root_.commutator ((G.extendField L).Point (L ⊗[K] S)) :=
    sends (G.restrictPoint L (L ⊗[K] S)).symm.toMonoidHom
      (sends (Point.extend (includeRight : S →ₐ[K] L ⊗[K] S)) hx)
  rw [← (Scalar.Extends.original K L A).part_natural (Scalar.Extends.original K L S)
    x.eval (extendPoint L x).eval (extend_eval L x) u b,mem.mp hb _ _ h,map_zero]

end
end PhaseTwo.Commutator
