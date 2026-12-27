import SpinCliffordLinear
import PhaseTwo.CoverNoFinite

/-!
# Closure of the graph of the field-point implementer
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open PhaseTwo.DerivedCover

namespace Closure
variable {X : Type} [Group X] (f : X →* G.Point K)

def dense : X →* (Hull.scheme f.range).Point K where
  toFun x := Hull.member f.range (show f x ∈ f.range from ⟨x,rfl⟩)
  map_one' := Hull.point_inj _ (by rw [Hull.incl_member,map_one,map_one])
  map_mul' x y := Hull.point_inj _ (by
    rw [map_mul (Hull.incl _).point,Hull.incl_member,Hull.incl_member,Hull.incl_member,map_mul])

theorem separates (a b : Hull.Coord f.range)
    (h : ∀ x, (dense f x).eval a = (dense f x).eval b) : a = b := by
  obtain ⟨a,rfl⟩ := Hull.onto f.range a
  obtain ⟨b,rfl⟩ := Hull.onto f.range b
  rw [← sub_eq_zero,← map_sub,Hull.zero_iff]
  rintro _ ⟨x,rfl⟩
  rw [map_sub,sub_eq_zero]
  exact h x

variable [Algebra.FiniteType K A]

theorem finite : Algebra.FiniteType K (Hull.Coord f.range) :=
  Algebra.FiniteType.of_surjective _ (Hull.onto f.range)

theorem integral (hn : NoFiniteImage X) : IsDomain (Hull.Coord f.range) := by
  let := finite f
  let H := neutral (⊤ : Subgroup ((Hull.scheme f.range).Point K))
  let := Hull.domain H (neutral_connected _)
  refine Function.Injective.isDomain (Hull.π H) ?_
  intro a b h
  apply separates f
  intro x
  have hx := hn.neutral (dense f) x
  exact congrArg (Hull.member H hx).eval h

end Closure

variable [CharP K 2] [IsAlgClosed K] (π : G.Hom (special K n alt))

namespace Graph

theorem field_exists (x : G.Point K) :
    ∃ z : (spinorGL K n).Point K, Realizes (value z) (toMatrix (π.point x)) := by
  obtain ⟨P,hP⟩ := (factor (special_test (π.point x)).1).realizer
  obtain ⟨z,rfl⟩ := value_exists (K := K) hP
  exact ⟨z,hP⟩

def implement : G.Point K →* (spinorGL K n).Point K where
  toFun x := (field_exists π x).choose
  map_one' := by
    apply value_injective
    have h := (field_exists π 1).choose_spec
    apply h.unique
    rw [map_one,map_one,map_one]
    exact Realizes.one
  map_mul' x y := by
    apply value_injective
    have h := (field_exists π (x*y)).choose_spec
    apply h.unique
    rw [map_mul,map_mul,map_mul]
    exact (field_exists π x).choose_spec.mul (field_exists π y).choose_spec

def both : G.Point K →* (prodGroup G (spinorGL K n)).Point K :=
  ((prodCoordinates G (spinorGL K n)).points K).symm.toMonoidHom.comp
    ((MonoidHom.id _).prod (implement π))

abbrev Y := Hull.scheme (both π).range
abbrev ring := Hull.Coord (both π).range

def first : (Y π).Hom G := (fstHom G (spinorGL K n)).comp (Hull.incl (both π).range)
def second : (Y π).Hom (spinorGL K n) :=
  (sndHom G (spinorGL K n)).comp (Hull.incl (both π).range)

theorem first_dense (x : G.Point K) : (first π).point (Closure.dense (both π) x) = x := by
  exact congrArg Prod.fst (((prodCoordinates G (spinorGL K n)).points K).apply_symm_apply
    (x,implement π x))

theorem second_dense (x : G.Point K) :
    (second π).point (Closure.dense (both π) x) = implement π x := by
  exact congrArg Prod.snd (((prodCoordinates G (spinorGL K n)).points K).apply_symm_apply
    (x,implement π x))

theorem realizes (z : (Y π).Point R) :
    Realizes (value ((second π).point z)) (toMatrix (π.point ((first π).point z))) := by
  have hu : Realizes (value ((second π).point (Y π).generic))
      (toMatrix (π.point ((first π).point (Y π).generic))) := by
    apply realizes_of_evaluations (fun x => (Closure.dense (both π) x).eval.toRingHom)
      (Closure.separates (both π))
    intro x
    change Realizes (value ((second π).point (Closure.dense (both π) x)))
      (toMatrix (π.point ((first π).point (Closure.dense (both π) x))))
    rw [first_dense,second_dense]
    exact (field_exists π x).choose_spec
  exact hu.map z.eval.toRingHom

end Graph

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
