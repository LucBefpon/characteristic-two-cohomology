import PhaseTwo.ManuscriptEarlyHullSurjection
import PhaseTwo.ManuscriptEarlyHullMultiplication
import AstraSprint.FaceCanonical
import AstraSprint.FaceTransfer

/-! # Weight-graded upper invariants in Proposition 7.1 -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

/-- The printed monoid Λ′_J, inside the character lattice. -/
abbrev Cut (d : F.Data) (J : Finset F.P) (L : AddSubgroup F.P) : AddSubmonoid F.P :=
  face d J ⊓ L.toAddSubmonoid

/-- A weight-graded algebra isomorphism of the full upper invariants
with the monoid algebra of the cut. The weight test uses the actual
torus action on the original algebra. -/
structure UpperIso (d : F.Data) (J : Finset F.P) (L : AddSubgroup F.P)
    (X : G.AlgebraAction B) where
  equiv : X.upperFixed F ≃ₐ[K] AddMonoidAlgebra K (Cut d J L)
  weight : ∀ (a : F.P) (x : X.upperFixed F), x.val ∈ d.weight X.rep a ↔
    ∀ i : Cut d J L, i.val ≠ a → (equiv x).coeff i = 0

namespace UpperIso
variable (e : UpperIso d J L X)

def monomial (i : Cut d J L) : X.upperFixed F := e.equiv.symm (single i 1)
def vector (i : Cut d J L) : B := (e.monomial i).val

theorem vector_ne (i : Cut d J L) : e.vector i ≠ 0 := by
  intro hz
  have h : e.monomial i = 0 := Subtype.ext hz
  have h' := congrArg e.equiv h
  rw [monomial,e.equiv.apply_symm_apply,map_zero] at h'
  have hc : (single i (1 : K)).coeff i = 0 :=
    congrArg (fun z : AddMonoidAlgebra K (Cut d J L) => z.coeff i) h'
  rw [coeff_single,Finsupp.single_eq_same] at hc
  exact one_ne_zero hc

theorem vector_weight (i : Cut d J L) : e.vector i ∈ d.weight X.rep i.val := by
  apply (e.weight _ (e.monomial i)).mpr
  intro j hj
  rw [monomial,e.equiv.apply_symm_apply,coeff_single,
    Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj rfl)]

theorem vector_mul (i j : Cut d J L) : e.vector i * e.vector j = e.vector (i+j) := by
  change (e.monomial i * e.monomial j).val = _
  rw [vector,monomial,monomial,monomial,← map_mul,single_mul_single,mul_one]

theorem vector_zero : e.vector 0 = 1 := by
  change (e.equiv.symm (1 : AddMonoidAlgebra K (Cut d J L))).val = _
  rw [map_one]
  rfl

theorem vector_highest [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (i : Cut d J L) : e.vector i ∈ Highest d X.rep i.val := by
  apply (highest_iff red).mpr
  refine ⟨e.vector_weight i,fun g hg => ?_⟩
  rw [X.act_rep]
  exact (e.monomial i).property g hg

include e in
theorem support [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (hx : x ∈ Highest d X.rep a) (hn : x ≠ 0) : a ∈ Cut d J L := by
  have hh := (highest_iff red).mp hx
  let z : X.upperFixed F := ⟨x,fun g hg => by rw [← X.act_rep]; exact hh.2 g hg⟩
  by_contra ha
  have hz : e.equiv z = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact (e.weight a z).mp hh.1 i (fun h => ha (h ▸ i.property))
  exact hn (congrArg Subtype.val (e.equiv.injective (hz.trans (map_zero _).symm)))

theorem line [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (i : Cut d J L) (hx : x ∈ Highest d X.rep i.val) :
    ∃ c : K, x = c • e.vector i := by
  have hh := (highest_iff red).mp hx
  let z : X.upperFixed F := ⟨x,fun g hg => by rw [← X.act_rep]; exact hh.2 g hg⟩
  let c := (e.equiv z).coeff i
  have hz : z = c • e.monomial i := by
    apply e.equiv.injective
    rw [map_smul,monomial,e.equiv.apply_symm_apply,smul_single,smul_eq_mul,mul_one]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_single]
    by_cases hj : j = i
    · subst j; rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hj]
    exact (e.weight _ z).mp hh.1 j (fun h => hj (Subtype.ext h))
  exact ⟨c,congrArg Subtype.val hz⟩

/-- Extend the normalized coordinate on each highest line to a linear
functional on the ambient algebra. No rational point of its spectrum
or finite generation is assumed. -/
def scalar (i : face d J) : B →ₗ[K] K :=
  if h : i.val ∈ L then
    (Module.Projective.exists_dual_eq_one K (e.vector_ne ⟨i.val,i.property,h⟩)).choose else 0

theorem scalar_off (i : face d J) (hi : i.val ∉ L) : e.scalar i = 0 := by
  rw [scalar,dite_eq_right hi]

theorem scalar_vector (i : face d J) (hi : i.val ∈ L) :
    e.scalar i (e.vector ⟨i.val,i.property,hi⟩) = 1 := by
  rw [scalar,dite_eq_left hi]
  exact (Module.Projective.exists_dual_eq_one K (e.vector_ne ⟨i.val,i.property,hi⟩)).choose_spec

theorem scalar_line [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (i : face d J) (hi : i.val ∈ L) (hx : x ∈ Highest d X.rep i.val) :
    e.scalar i x • e.vector ⟨i.val,i.property,hi⟩ = x := by
  obtain ⟨c,rfl⟩ := e.line red ⟨i.val,i.property,hi⟩ hx
  rw [map_smul,e.scalar_vector i hi,smul_eq_mul,mul_one]

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
