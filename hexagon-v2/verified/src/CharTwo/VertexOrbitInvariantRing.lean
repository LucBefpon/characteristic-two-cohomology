import CharTwo.VertexOrbitGeometry

/-!
# The full chain with the reduced subgroup scheme in the definition of R

The image equality also gives the square-root isomorphism of the
untwisted source with R. The dimensions of all three rings are D.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

/-- Functions fixed by right multiplication by the reduced stabilizer
over every commutative test algebra. -/
def reducedRight : Subalgebra K A where
  carrier := {a | (Hull.incl (X.stabilizer y)).RightFixed a}
  algebraMap_mem' _ _ _ _ _ _ := by rw [AlgHom.commutes,AlgHom.commutes]
  zero_mem' _ _ _ _ _ := by rw [map_zero,map_zero]
  one_mem' _ _ _ _ _ := by rw [map_one,map_one]
  add_mem' hu hv S _ _ g j := by rw [map_add,hu S g j,hv S g j,map_add]
  mul_mem' hu hv S _ _ g j := by rw [map_mul,hu S g j,hv S g j,map_mul]

theorem reducedRight_eq (hd : G.separating) :
    X.reducedRight y = G.rightInvariants (X.stabilizer y) :=
  Subalgebra.ext fun a => (X.mem_orbit_invariants y hd a).symm

namespace OrbitRow
variable {X y} {f : C →ₐ[K] X.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : X.OrbitRow y f F D)
include h

theorem reduced_ideal :
    RingHom.ker (Hull.incl (X.stabilizer y)).pull.toRingHom =
      (RingHom.ker (X.schemeStabilizer y).incl.pull.toRingHom).radical := by
  rw [SubgroupEquations.kernel,h.stabilizer_reduction]
  exact Ideal.ext (fun _ => Ideal.Quotient.eq_zero_iff_mem)

theorem right_eq : X.reducedRight y = G.rightInvariants (X.stabilizer y) :=
  Subalgebra.ext fun a => (h.invariants a).symm

/-- The manuscript's simultaneous chain of images, inside K[G]. -/
theorem chain :
    squareSet (X.orbitAt y).range ⊆ ↑(X.pullOrbit y f).range ∧
    ↑(X.pullOrbit y f).range = squareSet (X.reducedRight y) ∧
    (X.pullOrbit y f).range ≤ (X.orbitAt y).range ∧
    (X.orbitAt y).range ≤ X.reducedRight y := by
  rw [h.right_eq]
  exact ⟨h.coordinate_squares,h.image,h.restriction,h.invariant⟩

theorem bounds : X.OrbitBounds y f := by
  refine ⟨h.algebra_embedding,fun a ha => ?_⟩
  change a^2 ∈ ((X.pullOrbit y f).range : Set A)
  rw [h.image]
  exact ⟨a,ha,rfl⟩

theorem right_dimension : ringKrullDim ↥(X.reducedRight y) = D := by
  let φ := (X.orbitAt y).codRestrict (X.reducedRight y)
    (fun b => h.chain.2.2.2 (show X.orbitAt y b ∈ (X.orbitAt y).range from ⟨b,rfl⟩))
  have hs : Local.Squares φ.toRingHom := by
    intro a
    have hm : a.val^2 ∈ ((X.pullOrbit y f).range : Set A) := by
      rw [h.chain.2.1]
      exact ⟨a.val,a.property,rfl⟩
    obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (h.restriction hm)
    exact ⟨b,Subtype.ext hb⟩
  have hi : Function.Injective φ := fun _ _ he => h.locus_embedding (congrArg Subtype.val he)
  have hk : RingHom.ker φ.toRingHom ≤ nilradical B := by
    rw [(RingHom.injective_iff_ker_eq_bot φ.toRingHom).mp hi]
    exact bot_le
  exact (hs.dim hk).symm.trans h.dimension

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Taking square roots identifies the untwist with the invariant ring. -/
def squareRoot (h : X.OrbitRow y f F D) (s : G.Smooth) :
    Untwist K C ≃ₐ[K] X.reducedRight y :=
  (h.bounds.rootEquiv s).trans (Subalgebra.equivOfEq _ _ h.right_eq.symm)

theorem squareRoot_sq (s : G.Smooth) (x : Untwist K C) :
    (h.squareRoot s x).val^2 = X.pullOrbit y f (Untwist.val x) :=
  X.orbitRoot_sq y f s x

include h in
theorem source_dimension (s : G.Smooth) : ringKrullDim C = D :=
  (Untwist.of K C).ringKrullDim.trans ((h.squareRoot s).toRingEquiv.ringKrullDim.trans
    h.right_dimension)

end OrbitRow
end AlgebraAction
end
end CharTwo.AffineGroup
