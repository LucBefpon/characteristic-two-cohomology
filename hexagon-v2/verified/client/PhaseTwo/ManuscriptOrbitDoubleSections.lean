import PhaseTwo.ManuscriptOrbitDoubleChange
import PhaseTwo.ManuscriptOrbitDoubleDegree

/-!
# The shifted algebra of sections

In the Laurent coefficient of exponent m only the rows with
m ≥ −d(λ) can occur, with arbitrary entries in their section spaces.
This equivalence of membership tests identifies the entire subalgebra.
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

variable {A : Type} [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

abbrev sectionGrade := natural (faceDegreeGrading d J)

abbrev shifted := Family.Rees K (sectionGrade d J).selfFilt

theorem project_coeff (n : ℕ) (a : cartanFace d J) (i : face d J) :
    ((sectionGrade d J).proj n a).val.coeff i =
      if d.degree i.val = n then a.val.coeff i else 0 :=
  Indexed.coeff_project (cartanFaceFamily d J) (fun i => d.degree i.val) n a i

theorem cutoff (q : ℕ) (a : cartanFace d J) :
    a ∈ (sectionGrade d J).selfFilt q ↔
      ∀ i : face d J, d.degree i.val < q → a.val.coeff i = 0 := by
  change a ∈ (sectionGrade d J).tail q ↔ _
  rw [NatGrading.mem_tail_iff]
  constructor
  · intro h i hi
    have hp : 0 ≤ d.degree i.val := d.degree_nonneg (faceToΛ d J i)
    have hz := h (d.degree i.val).toNat (by omega)
    have he := project_coeff d J (d.degree i.val).toNat a i
    rw [hz,ite_eq_left (Int.toNat_of_nonneg hp).symm] at he
    exact he.symm
  intro h n hn
  apply Indexed.ext (cartanFaceFamily d J)
  intro i
  rw [project_coeff]
  change _ = 0
  split
  · next hi => exact h i (by omega)
  rfl

theorem shifted_iff (p : LaurentPolynomial (cartanFace d J)) :
    p ∈ shifted d J ↔
      ∀ (m : ℤ) (i : face d J), m < -d.degree i.val → (p.coeff m).val.coeff i = 0 := by
  change (∀ m : ℤ, p.coeff m ∈ (sectionGrade d J).selfFilt (-m).toNat) ↔ _
  apply forall_congr'
  intro m
  rw [cutoff]
  apply forall_congr'
  intro i
  have hp : 0 ≤ d.degree i.val := d.degree_nonneg (faceToΛ d J i)
  exact imp_congr_left (by omega)

theorem section_shift (i : face d J) (v : d.nabla i.val) :
    let a := (cartanFaceFamily d J).incl i v
    ((sectionGrade d J).selfConstantReesEquiv (Polynomial.C a)).val =
      AddMonoidAlgebra.single (-d.degree i.val) a := by
  intro a
  have hp : 0 ≤ d.degree i.val := d.degree_nonneg (faceToΛ d J i)
  have ha : a ∈ (sectionGrade d J).degSpace (d.degree i.val).toNat := by
    rw [degree_iff,Int.toNat_of_nonneg hp]
    intro j hj
    change (AddMonoidAlgebra.single i v.val).coeff j = 0
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne]
    exact fun he => hj (congrArg (fun k : face d J => d.degree k.val) he)
  have he := shift (sectionGrade d J) (AlgEquiv.refl : cartanFace d J ≃ₐ[K] cartanFace d J) ha
  rw [Int.toNat_of_nonneg hp] at he
  exact he

end PhaseTwo.ManuscriptOrbit.Double
