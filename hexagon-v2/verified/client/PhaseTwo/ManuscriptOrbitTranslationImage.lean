import PhaseTwo.ManuscriptOrbitTranslationBuild

/-!
# The ordinary reduced orbit closures and the intermediate affine scheme

We use the range of the orbit comorphism as the reduced coordinate
ring. The quotient on the group side is given by the fixed subalgebra
for the preimage of the lower scheme centralizer.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}

def quotient (j : D.Hom Y) (L : Subalgebra K A) : Subalgebra K A :=
  L ⊓ AlgHom.equalizer (co j) includeRight

theorem quotient_iff (j : D.Hom Y) (L : Subalgebra K A) (a : A) :
    a ∈ quotient j L ↔ a ∈ L ∧ Fixed j a := by
  rw [fixed_iff_co]
  rfl

def quotientIncl (j : D.Hom Y) (L : Subalgebra K A) : quotient j L →ₐ[K] L :=
  Subalgebra.inclusion (show quotient j L ≤ L from inf_le_left)

theorem quotientIncl_iff (j : D.Hom Y) (L : Subalgebra K A) (a : L) :
    Fixed j a.val ↔ a ∈ (quotientIncl j L).range := by
  constructor
  · exact fun ha => ⟨⟨_,(quotient_iff j L _).mpr ⟨a.property,ha⟩⟩,rfl⟩
  rintro ⟨b,rfl⟩
  exact ((quotient_iff j L b.val).mp b.property).2

theorem quotientIncl_injective (j : D.Hom Y) (L : Subalgebra K A) :
    Function.Injective (quotientIncl j L) := fun _ _ h => Subtype.ext (congrArg L.val h)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

abbrev ordinary (redY : Y.Reductive) (y : Null Y) := (fromOrbit redY y).range

theorem ordinary_ft (redY : Y.Reductive) (y : Null Y) :
    Algebra.FiniteType K (ordinary redY y) :=
  Algebra.FiniteType.of_surjective _ (fromOrbit redY y).rangeRestrict_surjective

theorem ordinary_le (redY : Y.Reductive) (y : Null Y) :
    ordinary redY y ≤ orbit_normal redY y := by
  rintro _ ⟨a,rfl⟩
  exact fromOrbit_mem redY y a

theorem project_ordinary {redY : Y.Reductive} {y : Null Y}
    (h : Central j (expPoint redY y).val) (μ : B →ₗ[K] K) (a : ordinary redY y) :
    project j μ a.val ∈ ordinary redY y := by
  obtain ⟨b,hb⟩ := a.property
  rw [← hb]
  change Y.generic.eval (project j μ (fromOrbit redY y b)) ∈ _
  rw [h.project_eval,Point.mul_eval]
  generalize Y.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add]
    exact Subalgebra.add_mem _ hx hy
  | tmul x b =>
    rw [productMap_apply_tmul]
    change slice μ (((shift j (expPoint redY y).val).eval x ⊗ₜ[K] (1 : A)) *
      (1 ⊗ₜ[K] (conjugated (expPoint redY y).val Y.generic).eval b)) ∈ _
    rw [tmul_mul_tmul,mul_one,one_mul,slice_tmul,← fromOrbit_eval]
    apply Subalgebra.smul_mem
    exact ⟨b,rfl⟩

variable [Algebra.FiniteType K C] (red : G.Reductive) (redY : Y.Reductive)
    {x : Null G} {y : Null Y} (he : π.point (expPoint redY y).val = (expPoint red x).val)

include he in
theorem projection_ambient (c : C) :
    π.pull (fromOrbit red x c) = fromOrbit redY y (π.pull c) := by
  change (π.point Y.generic).eval (fromOrbit red x c) =
    Y.generic.eval (fromOrbit redY y (π.pull c))
  rw [fromOrbit_eval,fromOrbit_eval,← Hom.point_eval]
  rw [conjugated,conjugated,map_mul,map_mul,map_inv,point_base,he]

def projection : ordinary red x →ₐ[K] ordinary redY y :=
  (π.pull.comp (ordinary red x).val).codRestrict _ (by
    rintro ⟨_,c,rfl⟩
    exact ⟨π.pull c,(projection_ambient red redY he c).symm⟩)

include he in
theorem projection_finite (hπ : CentralIsogeny π) :
    (projection red redY he).toRingHom.Finite := by
  let := π.pull.toRingHom.toAlgebra
  let : Module.Finite C A := hπ.finite
  let := (projection red redY he).toRingHom.toAlgebra
  let v : A →ₛₗ[(fromOrbit red x).rangeRestrict.toRingHom] ordinary redY y :=
    { (fromOrbit redY y).rangeRestrict.toAddMonoidHom with
      map_smul' := fun c a => by
        apply Subtype.ext
        change fromOrbit redY y (π.pull c * a) = π.pull (fromOrbit red x c) * fromOrbit redY y a
        rw [projection_ambient red redY he,map_mul] }
  exact Module.Finite.of_surjective v (fromOrbit redY y).rangeRestrict_surjective

end PhaseTwo.ManuscriptOrbit.Translation
