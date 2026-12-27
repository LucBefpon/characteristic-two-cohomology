import CharTwo.VertexHeightSystem
import CharTwo.LocalAffineDimension

/-!
# Krull dimension under the height comparison

The lifted normalization is finite and injective in the filtered
algebra. Prime chains in the two algebras have the same maximum
length by comparison with the same polynomial algebra.
-/

noncomputable section
namespace CharTwo.Vertex

open Free Regular MvPolynomial
set_option autoImplicit false

variable {σ K C R : Type} [Field K] [IsAlgClosed K]
    [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
    {H : ℤ → C → Prop} {J : Increasing K R} {d : ℕ} {r : σ → C}

omit [Algebra K R] in
theorem finite_embedding_dim [Finite σ] [IsDomain R] (f : Poly σ K →+* R)
    (hi : Function.Injective f) (hf : f.Finite) :
    ringKrullDim R = ↑(Nat.card σ) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  exact (CharTwo.Local.finite_point_dim f hi hf m).2

theorem Free.System.dimension [Finite σ] [IsDomain C] (P : System K H d r) :
    ringKrullDim C = ↑(Nat.card σ) :=
  finite_embedding_dim (aeval (R := K) r).toRingHom P.injective P.finite

namespace Transfer.Height

variable [IsDomain C] (E : Height K J H) (G : Grading (algebraMap K C) H)

include E G in
theorem dimension_of_system [Fintype σ] (P : System K H d r) :
    ringKrullDim R = ringKrullDim C := by
  classical
  let := Associated.domain E.equiv E.bottom
  choose s hs using fun i => E.representative (P.degree i)
  exact (finite_embedding_dim (aeval (R := K) s).toRingHom
    (injective P hs) (finite P hs G)).trans P.dimension.symm

include E G in
theorem dimension [Algebra.FiniteType K C] (h : Connected K H) :
    ringKrullDim R = ringKrullDim C := by
  obtain ⟨d,σ,hσ,r,P⟩ := system_exists G h
  exact E.dimension_of_system G P

end Transfer.Height
end CharTwo.Vertex
