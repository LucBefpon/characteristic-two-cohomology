import CharTwo.BarTruncatedOrbit
import CharTwo.BarTruncatedPoints

/-!
# The pointed truncated fiber of the orbit map

This argument treats the fiber assertion of `inputs/source/orbits.tex`,
Proposition `prop:degrees`. It does not select a group law on the fiber.

* `BarTruncatedTangent` defines the tangent space by the Leibniz rule at
  an augmentation and constructs dual coordinates.
* `BarTruncatedGeneration` proves generation modulo the square of the
  augmentation ideal, then ideal and algebra generation by Nakayama.
* `BarTruncatedModel` defines the literal polynomial quotient by the
  variable squares. Its squarefree monomials span, bounding the length.
* `BarTruncatedClassify` proves `Truncated.classify` by comparing the
  pointed surjection to the given length and tangent dimension.
* `BarTruncatedRank` bounds the tangent dimension of a fiber by the
  dimension upstairs minus a lower bound for the differential rank.
* `BarTruncatedOrbit` applies the bound to the map `OrbitRow.upper`.
  The orbit derivatives upstairs restrict to the orbit derivatives
  downstairs. A dense orbit upstairs and the chart theorem give the
  needed dimension bound. For any pointed presentation of the fiber
  of length two to the defect, `OrbitRow.fiber_classify` gives the
  indicated pointed isomorphism. The result below only needs a lower
  bound on that length.
* `BarTruncatedPoints` gives the resulting natural equivalence on all
  test algebras, with origin the zero tuple of square-zero elements.

The actual presentation as a tensor fiber and its length follow from
separate results on the covering orbit. These hypotheses are kept
explicit in the application here.
-/

namespace CharTwo.AffineGroup.AlgebraAction.OrbitRow
noncomputable section
set_option autoImplicit false

variable {K A B C H : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing H] [Algebra K H]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D) [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)
    [IsDomain A] [Algebra.FiniteType K B] {e : ℕ}
    (hr : Module.finrank K (Y.orbitDifferential y).range + e = D)
    (β : Y.reducedRight y →ₐ[K] H) (ε : H →ₐ[K] K)
    (hβ : Function.Surjective β) (hb : ∀ b, β (h.upper b) = algebraMap K H (y b))
    (hε : ε.comp β = Y.coverPoint y)

include h s hr hβ hb hε

theorem fiber_length_bound [Module.Finite K H] : Module.finrank K H ≤ 2 ^ e :=
  (Truncated.length_le ε (h.fiber_square_zero s β ε hβ hb)).trans
    (Nat.pow_le_pow_right (by decide) (h.fiber_tangent_bound s hr β ε hβ hb hε))

theorem fiber_classify_of_lower (hl : 2 ^ e ≤ Module.finrank K H) :
    Module.finrank K H = 2 ^ e ∧
      ∃ u : Truncated.Model K e ≃ₐ[K] H, ε.comp u.toAlgHom = Truncated.origin K e := by
  have : Module.Finite K H := Module.finite_of_finrank_pos (R := K) (M := H)
    ((pow_pos (by decide : 0 < (2 : ℕ)) e).trans_le hl)
  have he := (h.fiber_length_bound s hr β ε hβ hb hε).antisymm hl
  exact ⟨he, h.fiber_classify s hr β ε hβ hb hε he⟩

end
end CharTwo.AffineGroup.AlgebraAction.OrbitRow
