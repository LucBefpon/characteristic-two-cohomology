import PhaseTwo.ManuscriptOrbitDoubleRings
import CharTwo.FamilyUnit

/-!
# Integral and nonnegative height indices

The positive height Rees algebra in the double family and the integer
indexed algebra used for the section comparison coincide, parameter
included. Only nonnegative coefficients occur.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {g : NatGrading K R} (H : HeightFiltration g)

theorem laurent_pos (p : Polynomial R) (i : ℕ) :
    p.toLaurent.coeff i = p.coeff i :=
  Finsupp.mapDomain_apply_of_injective (Nat.cast_injective (R := ℤ))
    (AddMonoidAlgebra.coeff p) i

theorem laurent_neg (p : Polynomial R) {i : ℤ} (hi : ¬ 0 ≤ i) :
    p.toLaurent.coeff i = 0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [LaurentPolynomial.support_coeff_toLaurent]
  intro hm
  obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hm
  exact hi (Int.natCast_nonneg n)

theorem nonneg (m : ℕ) : H.toIncreasing.space m = H.W m := by
  change (if 0 ≤ (m : ℤ) then H.W (m : ℤ).toNat else ⊥) = _
  rw [ite_eq_left (Int.natCast_nonneg m),Int.toNat_natCast]

theorem neg (r : H.toIncreasing.rees) {i : ℤ} (hi : ¬ 0 ≤ i) : r.val.coeff i = 0 := by
  have h := r.property i
  change _ ∈ if 0 ≤ i then H.W i.toNat else ⊥ at h
  rwa [ite_eq_right hi,Submodule.mem_bot] at h

def toInteger : H.heightRees →ₐ[K] H.toIncreasing.rees where
  toFun p := ⟨p.val.toLaurent,fun i => by
    by_cases hi : 0 ≤ i
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [laurent_pos,nonneg]
      exact p.property m
    rw [laurent_neg p.val hi]
    exact Submodule.zero_mem _⟩
  map_one' := Subtype.ext (map_one Polynomial.toLaurent)
  map_mul' a b := Subtype.ext (map_mul Polynomial.toLaurent a.val b.val)
  map_zero' := Subtype.ext (map_zero Polynomial.toLaurent)
  map_add' a b := Subtype.ext (map_add Polynomial.toLaurent a.val b.val)
  commutes' c := Subtype.ext (Polynomial.toLaurent_C (algebraMap K R c))

def integer : H.heightRees ≃ₐ[K] H.toIncreasing.rees := by
  refine AlgEquiv.ofBijective (toInteger H) ⟨fun a b h => ?_,fun r => ?_⟩
  · exact Subtype.ext (Polynomial.toLaurent_injective (congrArg Subtype.val h))
  let p : Polynomial R := LaurentPolynomial.trunc r.val
  have hp (i : ℕ) : p.coeff i = r.val.coeff i := rfl
  refine ⟨⟨p,fun i => by rw [hp,← nonneg H]; exact r.property i⟩,?_⟩
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change p.toLaurent.coeff i = _
  by_cases hi : 0 ≤ i
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [laurent_pos,hp]
  rw [laurent_neg p hi,neg H r hi]

theorem integer_z : integer H H.zHeight = H.toIncreasing.parameter :=
  Subtype.ext Polynomial.toLaurent_X

end PhaseTwo.ManuscriptOrbit.Double
