import PhaseTwo.ManuscriptPicardPure

/-!
# Descent of the ordinary Picard group through a central isogeny

The isomorphism records the character on a trivialization upstairs.
The base ring can be replaced by any isomorphic ring, for example
the normalization of the corresponding orbit closure in a reductive
group containing the derived group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label
variable (m : Mark red redY π x y F w)

variable (e : R ≃+* orbit_normal red x)

def transferred : Grading ((baseMap red π x).comp e.toRingHom) (X m) where
  eig := eig m
  zero := (grading m).zero
  add := (grading m).add
  mul := (grading m).mul
  image a := by
    rw [eig_one m]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨e.symm b,congrArg (baseMap red π x) (e.apply_symm_apply b)⟩
    rintro ⟨r,rfl⟩
    exact ⟨e r,rfl⟩
  injective := (grading m).injective.comp e.injective
  unit := (grading m).unit

variable [IsDomain R]

omit [Algebra K R] in
theorem pure (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap) :
    (transferred m e).Pure := by
  intro I J h
  let g := ManuscriptOrbit.Translation.inclusion red redY π x y m.related
  let f := (baseMap red π x).comp e.toRingHom
  obtain ⟨u,v,hf⟩ := split_upstairs hs hc redY y h (g.toRingHom.comp e.toRingHom)
  have he (i : I) (j : J) : f (pair h i j) = (u i).val * (v j).val :=
    congrArg Subtype.val (hf i j)
  obtain ⟨χ,hu,hv⟩ := pure_factors m hn h f
    (fun r => (fixed_iff red m.isogeny x _).mpr ⟨e r,rfl⟩)
    (fun i => (u i).val) (fun j => (v j).val)
    (fun i => (u i).property) (fun j => (v j).property) he
  exact ⟨χ,Grading.paired h _ _ hu hv he⟩

omit [Algebra K R] in
theorem descent (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap) :
    ∃ ϕ : ClassGroup R ≃* X m, ∀ x χ, ϕ x = χ ↔ (transferred m e).Classifies x χ := by
  let := redY.domain
  exact Grading.classification (pure m e hs hc hn) (fun χ => strong m hn χ)

theorem group (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap) :
    letI := (group_normalization red x).target
    ∃ ϕ : ClassGroup (orbit_normal red x) ≃* X m, ∀ z χ, ϕ z = χ ↔ (grading m).Classifies z χ := by
  let := (group_normalization red x).target
  exact descent m (RingEquiv.refl _) hs hc hn

end Label
end PhaseTwo.ManuscriptPicard
