import PhaseTwo.ManuscriptEmbeddingModelDenominators

/-!
# The normalization criterion after one Frobenius power
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain S] {s : S}

theorem normal_of_power (hs : s ∈ conductor S) (e : ℕ)
    (h : ∀ a b z : S, s * a^(2^e) = b^(2^e) * z → b ∣ a) :
    IsIntegrallyClosed S := by
  let L := FractionRing S
  let f := algebraMap S L
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective S x
  have hn := nonZeroDivisors.ne_zero hb
  have hb' : f b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hn
  have ha : x * f b = f a := ((div_eq_iff hb').mp hx').symm
  have he : Equation (a^(2^e)) (b^(2^e)) := by
    refine (equation_iff (pow_ne_zero _ hn) (x := x^(2^e)) ?_).mpr (hx.pow _)
    rw [map_pow,map_pow,←mul_pow,ha]
  obtain ⟨z,hz⟩ := hs _ _ (pow_ne_zero _ hn) he
  obtain ⟨u,hu⟩ := h a b z hz
  refine ⟨u,?_⟩
  change f u = x
  apply (mul_left_inj' hb').mp
  rw [ha,hu,map_mul,mul_comm]

end
end PhaseTwo.ManuscriptEmbedding.Model
