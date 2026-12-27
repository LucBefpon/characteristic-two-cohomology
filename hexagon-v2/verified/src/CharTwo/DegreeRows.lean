import CharTwo.DegreeSquares
import CharTwo.VertexOrbitRankRows

/-!
# Field degrees and integral closures in both orbit rows

The differential ranks use the character lattice of the given group.
The point, its square relation and the orbit pullbacks are identical
in the statements about ranks, degrees and the image.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

structure DegreeFacts (h : Y.OrbitRow y f F D) (red : G.Reductive) (e : ℕ) : Prop where
  fields : h.FieldDegrees red e
  finite : (h.lower red.smooth).Finite ∧ (middle f).toRingHom.Finite ∧ h.upper.toRingHom.Finite
  universal : Local.UniversalHomeomorphism (h.lower red.smooth) ∧
    Local.UniversalHomeomorphism (middle f).toRingHom ∧ Local.UniversalHomeomorphism h.upper.toRingHom
  closure : h.Normalization red.smooth
  criterion : (↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
    e = 0 ∧ IsIntegrallyClosed B

theorem degree_facts [Algebra.FiniteType K B] (red : G.Reductive) {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    h.DegreeFacts red e :=
  ⟨h.field_degrees red hr,⟨h.finite_lower red.smooth,h.finite_middle red.smooth,
    h.finite_upper red.smooth⟩,h.universal red.smooth,h.normalization red,h.image_squares red hr⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open AlgebraAction
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}

theorem OrbitOnExt.degrees (o : d.OrbitOnExt red n hn x hx)
    (r : d.OrbitRanks red.smooth n hn x hx) :
    o.group.DegreeFacts red d.f ∧ o.lie.DegreeFacts red d.f := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact ⟨o.group.degree_facts red (by rw [r.group.rank,Nat.sub_add_cancel d.f_le_D]),
    o.lie.degree_facts red (by rw [r.lie.rank,Nat.sub_add_cancel d.f_le_D])⟩

theorem CascadeParameters.degrees (r : d.CascadeParameters) (h : G.Reductive)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0)
      (o : d.OrbitOnExt h r.n hn (∑ i, E i) hx),
      d.OrbitRanks h.smooth r.n hn (∑ i, E i) hx ∧
      o.group.DegreeFacts h d.f ∧ o.lie.DegreeFacts h d.f := by
  obtain ⟨hn,hx,_,o,m⟩ := r.orbit_with_ranks h hE
  exact ⟨hn,hx,o,m,o.degrees m⟩

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.CascadeParameters.degrees
