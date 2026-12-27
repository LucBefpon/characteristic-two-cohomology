import PhaseTwo.OrbitFace

/-!
# Rationality of the individual face sections

The left translation law on geometric points determines a unique coaction.
The inclusions and projections of all surviving summands intertwine the induced
representations over every test algebra.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

structure RationalArrow (X : G.AlgebraAction B) (Y : G.AlgebraAction C)
    (f : B →ₐ[K] C) : Prop where
  equivariant : X.Equivariant Y f
  tests : Representation.TestMap X.rep Y.rep f.toLinearMap

omit [Infinite K] in
theorem rational_arrow (h : X.Equivariant Y f) : RationalArrow X Y f :=
  ⟨h,(Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr (fun u x => h.on_rep u x))⟩

omit [Infinite K] in
theorem rational_arrow_ground (sep : G.separating) (h : PointEquivariant X Y f) :
    RationalArrow X Y f :=
  rational_arrow (AlgebraAction.equivariant_of_points sep fun g x => (h g x).symm)

variable (sep : G.separating) {Z : G.AlgebraAction (cartanFace d J)}
    (h : FaceTranslates d J Z)

include h in
theorem face_component (i : CharTwo.Extension.FaceData.face d J) :
    Z.rep.Intertwines (Induced.rep sep d.weights i.val) ((cartanFaceFamily d J).component i) := by
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  rw [Induced.onPoints,Z.act_rep]
  apply Subtype.ext
  exact funext fun y => (h g x i y).symm

include h in
theorem face_incl (i : CharTwo.Extension.FaceData.face d J) :
    (Induced.rep sep d.weights i.val).Intertwines Z.rep ((cartanFaceFamily d J).incl i) := by
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  apply Indexed.ext
  intro j
  apply congrArg Subtype.val (show (cartanFaceFamily d J).component j _ =
    (cartanFaceFamily d J).component j _ from ?_)
  erw [← (Representation.intertwines_points sep _ _ _).mp (face_component sep h j)]
  by_cases e : j = i
  · subst j
    erw [IndexedAlgebra.component_incl,IndexedAlgebra.component_incl]
  erw [(cartanFaceFamily d J).component_other e,(cartanFaceFamily d J).component_other e,map_zero]
  rfl

include h in
theorem face_value (i : CharTwo.Extension.FaceData.face d J) {S : Type} [CommRing S] [Algebra K S]
    (g y : G.Point S) (x : S ⊗[K] cartanFace d J) :
    Induced.value sep d.weights i.val y
        (((cartanFaceFamily d J).component i).baseChange S (Z.rep.onTest S g x)) =
      Induced.value sep d.weights i.val (g⁻¹*y)
        (((cartanFaceFamily d J).component i).baseChange S x) := by
  erw [← (Representation.intertwines_test _ _ _).mp (face_component sep h i) S g x,
    Induced.onTest]
  rfl

include h sep in
theorem face_coaction_unique {W : G.AlgebraAction (cartanFace d J)}
    (k : FaceTranslates d J W) : Z.ρ = W.ρ := by
  apply AlgebraAction.ext_points sep
  intro g
  apply AlgHom.ext
  intro z
  exact Indexed.ext _ fun i => funext fun y => (h g z i y).trans (k g z i y).symm

structure RationalFace (sep : G.separating) (d : F.Data) (J : Finset F.P)
    (Z : G.AlgebraAction (cartanFace d J)) : Prop where
  translates : FaceTranslates d J Z
  components : ∀ (i : CharTwo.Extension.FaceData.face d J),
    Representation.TestMap (Induced.rep sep d.weights i.val) Z.rep ((cartanFaceFamily d J).incl i) ∧
    Representation.TestMap Z.rep (Induced.rep sep d.weights i.val) ((cartanFaceFamily d J).component i)
  values : ∀ (i : CharTwo.Extension.FaceData.face d J) (S : Type) [CommRing S] [Algebra K S]
      (g y : G.Point S) (x : S ⊗[K] cartanFace d J),
    Induced.value sep d.weights i.val y
        (((cartanFaceFamily d J).component i).baseChange S (Z.rep.onTest S g x)) =
      Induced.value sep d.weights i.val (g⁻¹*y)
        (((cartanFaceFamily d J).component i).baseChange S x)

include h in
theorem rational_face : RationalFace sep d J Z :=
  ⟨h,fun i => ⟨(Representation.intertwines_test _ _ _).mp (face_incl sep h i),
    (Representation.intertwines_test _ _ _).mp (face_component sep h i)⟩,
    fun i _ _ _ => face_value sep h i⟩


end PhaseTwo.Rep
