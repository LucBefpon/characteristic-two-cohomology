import CharTwo.VertexCartanPairing

/-!
# Cartier trace on the two-sided cell, in coefficients

The coefficient of character a is taken in the middle torus argument
of f(u⁻¹ t⁻¹ n v). Positive derivatives act on both outside arguments.
The shift is the sum of positive roots, an integral character for all
isogeny types.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (q : d.SectionData)

def middle (a : F.P) (x : A) (u v : G.Point K) : K :=
  G.regular (d.regular_split.proj a (G.regularL u x)) (q.representative.n * v)

def bothTrace (x : A) : A :=
  G.σ (q.parameters.traceOp (G.σ (q.parameters.traceOp x)))

def Haar : Prop :=
  ∀ x : A, ∃ y : A, ∀ u ∈ F.U, ∀ v ∈ F.U, ∀ b : F.P,
    q.middle (d.rootSum + (b+b)) (q.bothTrace x) u v = q.middle b y u v ^ 2

end
end CharTwo.AffineGroup.Flag.Data.SectionData
