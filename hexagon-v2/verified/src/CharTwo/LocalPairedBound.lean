import CharTwo.LocalPoint
import CharTwo.LocalPageDegree
import CharTwo.LocalPolynomialDimension

/-!
# Local bound and equality criterion in paired coordinates

The rank of the linear part is the number of pairs. The cohomology
of the residual differential supplies the remaining contribution to
dimension and the coefficient algebra of the associated graded.
-/

namespace CharTwo.Local
noncomputable section
open Symbol

theorem GradedAt.trans {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {W : ℕ → Ideal A} [Filtration W] {p : Ideal A} [p.IsPrime]
    {H : ℕ → B → Prop} {J : ℕ → C → Prop} (g : GradedAt (K := K) W p H)
    (f : B ≃ₐ[K] C) (hf : ∀ n x, H n x ↔ J n (f x)) : GradedAt (K := K) W p J := by
  obtain ⟨e,h⟩ := g
  exact ⟨e.trans f, fun n z => (h n z).trans (hf n _)⟩

abbrev outerCommRing (I R : Type) [CommRing R] : CommRing (MvPolynomial I R) := inferInstance

variable {ι I J K : Type} [Field K] [CharP K 2] [Finite I] [Finite J]
    {D : Differential K (Q ι K)} {x : ι → K} {hx : Vertex.ZeroOf D x}
    {E : Differential K (Q J K)} {P : Split (Pairs.Slots I J) K}
    (c : Chart hx P) (M : Pairs.Model P E) [IsDomain E.H]

local instance : CommRing (MvPolynomial I E.H) := outerCommRing I E.H

include M in
theorem Pairs.Model.dim : ringKrullDim P.E₂ = ↑(Nat.card I) + ringKrullDim E.H := by
  let := E.cohomology_finiteType
  let := isJacobsonRing_of_finiteType (A := K) (B := E.H)
  let := Algebra.FiniteType.isNoetherianRing K E.H
  obtain ⟨d,h⟩ := affine_dim K E.H
  rw [M.dim_eq, mvpoly_dim I h, h, Nat.cast_add]

include c M

theorem paired_bound : ringKrullDim (Vertex.PointLocal hx) ≤
    ↑(Nat.card I) + ringKrullDim E.H := c.local_bound.trans_eq M.dim

/-- The local ring is a domain and the comparison respects every
cohomological degree, with each new indeterminate assigned degree two. -/
theorem paired_equality (he : ↑(Nat.card I) + ringKrullDim E.H ≤
    ringKrullDim (Vertex.PointLocal hx)) :
    IsDomain (Vertex.PointLocal hx) ∧
    GradedAt (A := D.H) (K := K) (L D (cochainIdeal x)) (Vertex.pointIdeal hx)
      (Weighted (I := I) E) := by
  let := E.cohomology_finiteType
  let := M.domain
  obtain ⟨d, hd⟩ := affine_dim K E.H
  have hdim := M.dim
  rw [hd, ← Nat.cast_add] at he hdim
  have hlt : ringKrullDim P.E₂ < ↑(Nat.card I+d+1) := by
    rw [hdim]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
  exact ⟨c.local_domain _ hlt he, (c.local_graded _ hlt he).trans (C := MvPolynomial I E.H) (J := Weighted E) M.equiv M.degree_iff⟩

end
end CharTwo.Local
