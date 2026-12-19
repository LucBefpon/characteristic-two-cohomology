import CharTwo.OrbitImages
import CharTwo.VertexSchemeNormal
import CharTwo.VertexSubgroupEquations
import CharTwo.VertexCharacters

/-!
# The stabilizer and its reduction in the orbit theorem

The fibre in the group over the chosen point is represented before
reduction. Its radical ideal cuts out exactly the hull of the stabilizer
on geometric points. Invariants of this hull are tested on arbitrary
commutative algebras, including those with nilpotents.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}
open scoped TensorProduct
open Algebra.TensorProduct

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

/-- The scheme-theoretic fibre of the orbit map at its base point. -/
def schemeStabilizer : G.SubgroupEquations where
  ideal := Ideal.span (Set.range fun b : B => X.orbitAt y b - algebraMap K A (y b))
  points S _ _ :=
    let p := (Algebra.ofId K S).comp y
    { carrier := {g | X.point p g⁻¹ = p}
      one_mem' := by change X.point p (1 : G.Point S)⁻¹ = p; rw [inv_one,X.point_one]
      mul_mem' := by
        intro g h hg hh
        change X.point p (g*h)⁻¹ = p
        rw [mul_inv_rev,X.point_mul,show X.point p h⁻¹ = p from hh]
        exact hg
      inv_mem' := by
        intro g hg
        change X.point p g⁻¹⁻¹ = p
        rw [inv_inv]
        calc
          _ = X.point (X.point p g⁻¹) g := congrArg (X.point · g) (Eq.symm hg)
          _ = p := by rw [←X.point_mul,inv_mul_cancel,X.point_one] }
  test S _ _ g := by
    change X.point ((Algebra.ofId K S).comp y) g⁻¹ = _ ↔ _
    rw [←X.orbitAt_comp,Ideal.span_le]
    constructor
    · rintro h _ ⟨b,rfl⟩
      change g.eval (_ - _) = 0
      rw [map_sub,sub_eq_zero,AlgHom.commutes]
      exact DFunLike.congr_fun h b
    intro h
    apply AlgHom.ext
    intro b
    have he : g.eval (X.orbitAt y b - algebraMap K A (y b)) = 0 := h (Set.mem_range_self b)
    rw [map_sub,sub_eq_zero,AlgHom.commutes] at he
    exact he

theorem schemeStabilizer_test (g : G.Point S) :
    g ∈ ((X.schemeStabilizer y).incl.point (R := S)).range ↔
      X.point ((Algebra.ofId K S).comp y) g⁻¹ = (Algebra.ofId K S).comp y := by
  rw [SubgroupEquations.range]
  rfl

theorem schemeStabilizer_field :
    (X.schemeStabilizer y).points K = X.stabilizer y := by
  apply Subgroup.ext
  intro g
  change X.point ((Algebra.ofId K K).comp y) g⁻¹ = _ ↔ _
  rw [←X.orbitAt_comp,←Subgroup.inv_mem_iff (H := X.stabilizer y),X.mem_stabilizer]
  have he : g.eval.comp (X.orbitAt y) = y.comp (X.act g⁻¹) :=
    AlgHom.ext (X.orbitAt_eval y g)
  rw [he]
  rfl

theorem stabilizer_closed : G.Closed (X.stabilizer y : Set (G.Point K)) := by
  rw [←X.schemeStabilizer_field,←SubgroupEquations.range]
  exact (X.schemeStabilizer y).immersion.image_closed

/-- Equality of the ideals defining the two models of the reduced stabilizer. -/
theorem stabilizer_radical [IsAlgClosed K] [Algebra.FiniteType K A] :
    (X.schemeStabilizer y).ideal.radical = Hull.ideal (X.stabilizer y) := by
  rw [← X.schemeStabilizer_field]
  apply Ideal.ext
  intro a
  rw [←Vertex.vanishes_iff_radical K]
  constructor
  · intro h g hg
    exact h g.eval (((X.schemeStabilizer y).test K _).mp hg)
  intro h f hf
  exact h ⟨f⟩ (((X.schemeStabilizer y).test K _).mpr hf)

end AlgebraAction

/-- Right invariance under the subgroup scheme, as an identity on all test rings. -/
def Hom.RightFixed {D : AffineGroup K B} (i : D.Hom G) (a : A) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (j : D.Point S),
    (g * i.point j).eval a = g.eval a

theorem Hom.rightFixed_iff {D : AffineGroup K B} (i : D.Hom G)
    (hg : G.separating) (hd : D.separating) (a : A) :
    i.RightFixed a ↔ a ∈ G.rightInvariants (i.point (R := K)).range := by
  constructor
  · rintro h _ ⟨j,rfl⟩
    apply hg
    intro g
    change G.regular (G.regularR (i.point j) a) g = g.eval a
    rw [G.regular_right]
    exact h K g j
  intro h
  let p : G.Point (A ⊗[K] B) := ⟨includeLeft⟩
  let q : D.Point (A ⊗[K] B) := ⟨includeRight⟩
  have at_pair {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (j : D.Point S) :
      productMap g.eval j.eval ((p * i.point q).eval a) = (g * i.point j).eval a := by
    let e := productMap g.eval j.eval
    have hp : Point.extend e p = g := Point.ext (AlgHom.ext (product_left _ _))
    have hq : Point.extend e (i.point q) = i.point j :=
      congrArg i.point (show Point.extend e q = j from Point.ext (AlgHom.ext (product_right _ _)))
    change (Point.extend e (p * i.point q)).eval a = _
    rw [map_mul,hp,hq]
  have he : (p * i.point q).eval a = p.eval a := by
    apply hg.mixed_ext hd
    intro g j
    rw [at_pair,show productMap g.eval j.eval (p.eval a) = g.eval a from product_left _ _ _]
    exact (G.regular_right a (i.point j) g).symm.trans
      (congrArg (fun t : A => g.eval t) (h _ ⟨j,rfl⟩))
  intro S _ _ g j
  rw [←at_pair,he]
  exact product_left _ _ _

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

/-- The right invariants used in the orbit calculations agree with those
of the reduction of the scheme stabilizer. -/
theorem mem_orbit_invariants (hg : G.separating) (a : A) :
    a ∈ G.rightInvariants (X.stabilizer y) ↔
      (Hull.incl (X.stabilizer y)).RightFixed a := by
  rw [Hom.rightFixed_iff _ hg (Hull.separating _),Hull.rational _ (X.stabilizer_closed y)]

end AlgebraAction
end
end CharTwo.AffineGroup
