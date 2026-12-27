import PhaseTwo.ManuscriptOrbitTranslationNakayama
import PhaseTwo.ManuscriptOrbitTranslationPresent
import PhaseTwo.ManuscriptOrbitTranslationBirational
import PhaseTwo.ManuscriptTransferVertex

/-!
# Propagation of the local isomorphism

Left translations on the two groups preserve the corresponding ordinary
orbit algebras. They commute with the right action defining the
intermediate ring. The conductor is therefore stable, and an element
nonvanishing at the identity forces it to be the unit ideal.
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
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.ManuscriptTransfer

theorem left_eval (g : Y.Point K) (t : Y.Point R) (a : A) :
    t.eval (Arc.leftPull g a) = ((base R g)⁻¹ * t).eval a := by
  change (Point.extend t.eval ((base A g)⁻¹ * Y.generic)).eval a = _
  rw [map_mul,map_inv,extend_base,extend_generic]

theorem projected_left (π : Y.Hom G) (g : Y.Point K) (a : C) :
    π.pull (Arc.leftPull (π.point g) a) = Arc.leftPull g (π.pull a) := by
  change (π.point Y.generic).eval (Arc.leftPull (π.point g) a) =
    Y.generic.eval (Arc.leftPull g (π.pull a))
  rw [left_eval,left_eval,← Hom.point_eval,map_mul,map_inv,point_base]

theorem fixed_left {a : A} (ha : Fixed j a) (g : Y.Point K) : Fixed j (Arc.leftPull g a) := by
  intro R _ _ t d
  rw [left_eval,left_eval,← mul_assoc,ha R _ d]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem identify_act (redY : Y.Reductive) (y : Null Y) (g : Y.Point K)
    (a : GroupCoord redY y) :
    (identify redY y ((groupAction redY y).act g a)).val =
      Arc.leftPull g (identify redY y a).val :=
  (groupAction redY y).orbitAt_act (groupPoint redY y) g a

theorem ordinary_left (redY : Y.Reductive) (y : Null Y) (g : Y.Point K)
    {a : A} (ha : a ∈ ordinary redY y) : Arc.leftPull g a ∈ ordinary redY y := by
  obtain ⟨c,hc⟩ := (identify redY y).surjective ⟨a,ha⟩
  have he := identify_act redY y g c
  rw [hc] at he
  exact he ▸ (identify redY y ((groupAction redY y).act g c)).property

variable [Algebra.FiniteType K C] (red : G.Reductive) (redY : Y.Reductive)
    {x : Null G} {y : Null Y} (he : π.point (expPoint redY y).val = (expPoint red x).val)

theorem stable_conductor (hπ : CentralIsogeny π) (g : G.Point K) (a : GroupCoord red x)
    (ha : identify red x a ∈ conductorIdeal (birational red redY he hπ)) :
    identify red x ((groupAction red x).act g a) ∈ conductorIdeal (birational red redY he hπ) := by
  obtain ⟨u,rfl⟩ := hπ.point_surjective g
  intro b
  obtain ⟨hb,hf⟩ := (quotient_iff _ _ b.val).mp b.property
  let c : intermediate red redY π x y :=
    ⟨Arc.leftPull u⁻¹ b.val,(quotient_iff _ _ _).mpr
      ⟨ordinary_left redY y _ hb,fixed_left hf _⟩⟩
  obtain ⟨r,hr⟩ := ha c
  have hr' : π.pull r.val = π.pull (identify red x a).val * Arc.leftPull u⁻¹ b.val :=
    congrArg (intermediate red redY π x y).val hr
  refine ⟨⟨Arc.leftPull (π.point u) r.val,ordinary_left red x _ r.property⟩,Subtype.ext ?_⟩
  change π.pull (Arc.leftPull (π.point u) r.val) =
    π.pull (identify red x ((groupAction red x).act (π.point u) a)).val * b.val
  rw [identify_act,projected_left,projected_left,hr',map_mul,
    ← AlgHom.comp_apply (Arc.leftPull u) (Arc.leftPull u⁻¹),
    ← Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one,AlgHom.id_apply]

theorem conductor_at_one (hπ : CentralIsogeny π) (c : ordinary red x)
    (hc : c ∈ conductorIdeal (birational red redY he hπ)) (ho : origin red x c = 1) :
    Function.Surjective (birational red redY he hπ) := by
  let i := birational red redY he hπ
  let I := (conductorIdeal i).comap (identify red x).toAlgHom.toRingHom
  let a := (identify red x).symm c
  have ha : a ∈ I := by
    change identify red x ((identify red x).symm c) ∈ conductorIdeal i
    rwa [AlgEquiv.apply_symm_apply]
  have hv : 1-a ∈ groupVertex red x := by
    rw [← (group_origin red x).choose_spec.2]
    change (group_origin red x).choose (1-a) = 0
    rw [map_sub,map_one,show (group_origin red x).choose a = 1 from ho,sub_self]
  have hu : 1 ∈ I := vertex red x I (stable_conductor red redY he hπ) a ha hv
  change identify red x 1 ∈ conductorIdeal i at hu
  rw [map_one] at hu
  intro b
  have hb : i 1 * b ∈ i.range := hu b
  rwa [map_one,one_mul] at hb

end PhaseTwo.ManuscriptOrbit.Translation
