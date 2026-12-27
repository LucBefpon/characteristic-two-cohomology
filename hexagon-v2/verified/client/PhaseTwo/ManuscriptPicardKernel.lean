import PhaseTwo.ManuscriptPicardLocus
import PhaseTwo.ManuscriptPicardMean
import PhaseTwo.DerivedCoverSemisimpleDef

/-!
# The connected kernel of the derived covering map

The finite map is allowed to have image the derived group. Its kernel
is formed scheme-theoretically before taking the component at one.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open DerivedCover

theorem Diagonal.closed (d : Diagonal H) (hj : j.ClosedImmersion) : Diagonal N := by
  obtain ⟨s,hs,hspan⟩ := d
  refine ⟨s.image j.pull,?_,top_unique ?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    apply group_like
    · have h := (hs a ha).eval_one (S := K)
      rw [← map_one (j.point (R := K))] at h
      exact h
    intro T _ _ z z'
    change (j.point (z*z')).eval a = (j.point z).eval a * (j.point z').eval a
    rw [map_mul,(hs a ha).eval_mul]
  rintro b -
  obtain ⟨a,rfl⟩ := hj b
  have h : a ∈ Submodule.span K (s : Set B) := by rw [hspan]; trivial
  induction h using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (Finset.mem_image_of_mem _ ha)
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

abbrev kernel (π : H.Hom G) := SchemeKernel.equations π

def connected (π : H.Hom G) (hf : π.pull.toRingHom.Finite) :
    (kernel π).scheme.SubgroupEquations :=
  letI : Module.Finite K (kernel π).Coord := Rep.isoKernel_finite hf
  Identity.equations (kernel π).scheme

def inclusion (π : H.Hom G) (hf : π.pull.toRingHom.Finite) :
    (connected π hf).scheme.Hom H := (kernel π).incl.comp (connected π hf).incl

theorem inclusion_closed (hf : π.pull.toRingHom.Finite) :
    (inclusion π hf).ClosedImmersion :=
  (connected π hf).immersion.comp (kernel π).immersion

theorem inclusion_ker (hf : π.pull.toRingHom.Finite) (z : (connected π hf).scheme.Point T) :
    π.point ((inclusion π hf).point z) = 1 := by
  change (kernel π).incl.point ((connected π hf).incl.point z) ∈ (π.point (R := T)).ker
  rw [← SchemeKernel.range π T]
  exact ⟨_,rfl⟩

theorem inclusion_range (hf : π.pull.toRingHom.Finite) (x : H.Point T) :
    x ∈ ((inclusion π hf).point (R := T)).range ↔
      π.point x = 1 ∧ x ∈ Identity.localPoints H T := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨inclusion_ker hf z,?_⟩
    intro L _ _ _ t
    have h : (connected π hf).incl.point z ∈ Identity.localPoints (kernel π).scheme T := by
      change _ ∈ (connected π hf).points T
      rw [← (connected π hf).range]
      exact ⟨_,rfl⟩
    change (kernel π).incl.point (Point.extend t ((connected π hf).incl.point z)) = _
    rw [h L t,map_one]
  rintro ⟨hx,hx'⟩
  obtain ⟨z,rfl⟩ := (show x ∈ ((kernel π).incl.point (R := T)).range from
    (SchemeKernel.range π T).symm ▸ (show x ∈ (π.point (R := T)).ker from hx))
  have hz : z ∈ (connected π hf).points T := by
    intro L _ _ _ t
    apply (kernel π).immersion.injective
    rw [map_one]
    exact hx' L t
  rw [← (connected π hf).range] at hz
  obtain ⟨u,rfl⟩ := hz
  exact ⟨u,rfl⟩

/-- Structural conditions on the simply connected cover composed with
the inclusion of the derived subgroup. The image condition is expressed
using all geometric characters of the ambient group. -/
structure Cover (π : H.Hom G) : Prop where
  finite : π.pull.toRingHom.Finite
  central : ∀ (T : Type) [CommRing T] [Algebra K T] (z : H.Point T),
    π.point z = 1 → z ∈ Subgroup.center (H.Point T)
  diagonal : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
    Diagonal ((kernel π).scheme.extendField L)
  image : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (x : G.Point L),
    (∀ χ : (G.extendField L).NaturalCharacter, χ.hom L ((G.restrictPoint L L).symm x) = 1) →
      ∃ y : H.Point L, π.point y = x

theorem Cover.diagonal_connected (h : Cover π) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    Diagonal ((connected π h.finite).scheme.extendField L) :=
  (h.diagonal L).closed (ABReview.closed_scalar L (connected π h.finite).immersion)

theorem Cover.kernel_finite (h : Cover π) (L : Type) [Field L] [Algebra K L] :
    Finite (π.point (R := L)).ker := by
  let : Module.Finite K (kernel π).Coord := Rep.isoKernel_finite h.finite
  let C := (kernel π).scheme
  let := finite_scheme_points (C.extendField L)
  let : Finite (C.Point L) := Finite.of_equiv _ (C.restrictPoint L L).toEquiv
  rw [← SchemeKernel.range π L]
  exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)

end PhaseTwo.ManuscriptPicard.Unipotent
