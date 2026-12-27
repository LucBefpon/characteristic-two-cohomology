import PhaseTwo.ManuscriptOrbitTranslationLabel

/-!
# Scheme equations of the central translation subgroup

The kernel of the commutator pullback cuts out the claimed subgroup
on arbitrary test algebras. The ambient torus is closed, and the
fixed-lattice equations come from restrictions of ambient functions.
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


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}

theorem factors {f : A →ₐ[K] B} {g : A →ₐ[K] R}
    (h : ∀ a : A, f a = 0 → g a = 0) :
    ∃ p : f.range →ₐ[K] R, p.comp f.rangeRestrict = g := by
  let q := f.rangeRestrict
  have hq := f.rangeRestrict_surjective
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker g.toRingHom := fun a ha =>
    h a (congrArg Subtype.val (show q a = 0 from ha))
  exact ⟨q.liftOfSurjective hq g hk,AlgHom.ext fun a => by
    rw [AlgHom.comp_apply,AlgHom.liftOfSurjective_apply]⟩

variable [IsAlgClosed K]

theorem minus_vanishing {z : Y.Point R} {v : Y.Point B}
    (hv : v ∈ minus π F w B) (hz : ∀ a : A, v.eval a = 0 → z.eval a = 0) :
    z ∈ minus π F w R := by
  obtain ⟨hk,t,ht,rfl⟩ := (minus_iff π F w v).mp hv
  have he : z ∈ (F.T.splitMap.hom R).range := by
    rw [F.T.splitMap_range,Hull.points]
    have hh : F.T.splitMap.hom B t ∈ (F.T.splitMap.hom B).range := ⟨t,rfl⟩
    rw [F.T.splitMap_range,Hull.points] at hh
    exact fun a ha => hz a (hh a ha)
  obtain ⟨u,rfl⟩ := he
  have hh := fun a b (h : (F.T.splitMap.hom B t).eval a = (F.T.splitMap.hom B t).eval b) =>
    sub_eq_zero.mp ((map_sub (F.T.splitMap.hom R u).eval a b).symm.trans
      (hz (a-b) (by rw [map_sub,h,sub_self])))
  refine ⟨?_,u,?_,rfl⟩
  · apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Hom.point_eval,Point.one_eval,← AlgHom.commutes (F.T.splitMap.hom R u).eval]
    apply hh
    rw [← Hom.point_eval,hk,Point.one_eval,AlgHom.commutes]
  intro a ha
  have ht' := ht a ha
  have h := hh (F.T.charLift a) 1 (by
    rw [char_test,monomial_test,map_one]
    exact congrArg Units.val ht')
  rw [char_test,monomial_test,map_one] at h
  exact Units.ext h

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {x : Null G} {m : Y.Point K}

theorem minus_ideal (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj m n) (he : π.point m = (expPoint red x).val) (z : Y.Point R) :
    z ∈ minus π F w R ↔ ∀ a : A, (shift (fiber red π x).incl m).eval a = 0 → z.eval a = 0 := by
  refine ⟨fun hz => ?_,minus_vanishing (shift_minus red redY hπ d hn hi ho hc he)⟩
  obtain ⟨S,_,_,e,hf,v,hv⟩ := lift_minus red hπ hn hi hc he hz
  intro a ha
  apply hf
  change (Point.extend e z).eval a = e 0
  rw [← hv,map_zero]
  change v.eval ((shift (fiber red π x).incl m).eval a) = _
  rw [ha,map_zero]

end PhaseTwo.ManuscriptOrbit.Translation
