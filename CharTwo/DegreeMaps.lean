import CharTwo.VertexOrbitInvariantRing
import CharTwo.DegreeMiddle

/-!
# The three inclusions for a dense orbit

Write B for the coordinate ring of the locus and C for the cohomology
or Tate algebra. The maps from left to right are

    B → C → B → R

where R consists of the functions on G fixed on the right by the
reduced stabilizer. The first copy of B is identified with B². The
middle map is the actual restriction, and the last map is orbit pullback.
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


def upper (h : Y.OrbitRow y f F D) : B →ₐ[K] Y.reducedRight y :=
  (Y.orbitAt y).codRestrict (Y.reducedRight y) fun b =>
    h.chain.2.2.2 (show Y.orbitAt y b ∈ (Y.orbitAt y).range from ⟨b,rfl⟩)

theorem upper_val (b : B) : (h.upper b).val = Y.orbitAt y b := rfl

theorem upper_injective : Function.Injective h.upper :=
  fun _ _ e => h.locus_embedding (congrArg Subtype.val e)

def middle (f : C →ₐ[K] Y.firstInvariants) : C →ₐ[K] B := Y.firstInvariants.val.comp f

theorem middle_apply (a : C) : middle f a = (f a).val := rfl

include h in
theorem middle_injective : Function.Injective (middle f) :=
  fun _ _ e => h.bounds.injective (Subtype.ext e)

include h in
theorem contains_squares (x : B) : ∃ a, (f a).val = x^2 := by
  have ht := h.coordinate_squares (show Y.orbitAt y (x^2) ∈ squareSet (Y.orbitAt y).range from
    ⟨Y.orbitAt y x,⟨x,rfl⟩,(map_pow _ _ _).symm⟩)
  obtain ⟨a,ha⟩ := (AlgHom.mem_range _).mp ht
  exact ⟨a,h.locus_embedding ha⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

def roots (h : Y.OrbitRow y f F D) (s : G.Smooth) : C ≃+* Y.reducedRight y :=
  (Untwist.of K C).trans (h.squareRoot s).toRingEquiv

theorem upper_middle (a : C) : h.upper (middle f a) = (h.roots s a)^2 :=
  Subtype.ext (h.squareRoot_sq s (Untwist.of K C a)).symm

/-- B → C represents the inclusion of B² in the restriction image. -/
def lower (h : Y.OrbitRow y f F D) (s : G.Smooth) : B →+* C :=
  (h.roots s).symm.toRingHom.comp h.upper.toRingHom

theorem lower_injective : Function.Injective (h.lower s) :=
  (h.roots s).symm.injective.comp h.upper_injective

theorem middle_lower (x : B) : middle f (h.lower s x) = x^2 := by
  apply h.upper_injective
  rw [h.upper_middle s,map_pow]
  exact congrArg (· ^ 2) ((h.roots s).apply_symm_apply (h.upper x))

theorem lower_middle (a : C) : h.lower s (middle f a) = a^2 := by
  apply h.middle_injective
  rw [h.middle_lower s,map_pow]

include h s in
theorem middle_range (b : B) : b ∈ Set.range (middle f) ↔ b ∈ Y.lieInvariants := by
  let := h.domain
  rw [← Y.first_eq_lie]
  constructor
  · rintro ⟨a,rfl⟩
    exact (f a).property
  · intro hb
    obtain ⟨a,ha⟩ := h.bounds.surjective s h.contains_squares ⟨b,hb⟩
    exact ⟨a,congrArg Subtype.val ha⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
