import PhaseTwo.ManuscriptOrbitTranslationMinors

/-!
# The label of the translation commutator

The image of the preimage of the lower centralizer is exactly C₋.
We realize any such translate over an injective free extension by
conjugating with a torus element at the open representative.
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

theorem move_conjugator {m : Y.Point K} {z b : Y.Point R}
    (hc : IsConj n m) (hz : z ∈ Subgroup.center (Y.Point R))
    (hb : conjugated n b = z * base R n) :
    ∃ g : Y.Point R, conjugated m g = z * base R m := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp hc
  refine ⟨base R u * b * (base R u)⁻¹,?_⟩
  have e := congrArg (fun x => base R u * x * (base R u)⁻¹) hb
  simp only [conjugated,base_mul,base_inv] at e ⊢
  rw [← mul_assoc (base R u) z,Subgroup.mem_center_iff.mp hz] at e
  calc
    _ = base R u * (b * base R n * b⁻¹) * (base R u)⁻¹ := by group
    _ = _ := e.trans (by group)

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem conjugate_minus (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    {z : Y.Point R} (hz : z ∈ minus π F w R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (e : R →ₐ[K] S),
      Function.Injective e ∧ ∃ b : Y.Point S,
        conjugated n b = Point.extend e z * base S n := by
  obtain ⟨_,t,ht,rfl⟩ := (minus_iff π F w z).mp hz
  obtain ⟨S,_,_,_,htow,hu,_,v,hv⟩ := (cor_translations_scheme (K := K) (w := w) t).mp ht
  refine ⟨S,_,_,IsScalarTower.toAlgHom K R S,hu,F.T.splitMap.hom S v,?_⟩
  have hm := normalizer_on_rings hn v
  have hi' : (base S n)⁻¹ = base S n := by rw [← base_inv,(invol_iff _).mp hi]
  have he : (F.T.splitMap.hom S (torusActRing w.toLinearMap v))⁻¹ * base S n =
      base S n * (F.T.splitMap.hom S v)⁻¹ := by
    have h₂ : base S n * base S n = 1 := inv_eq_iff_mul_eq_one.mp hi'
    rw [← hm,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,h₂,mul_one,hi']
  rw [F.T.splitMap.natural]
  change _ = F.T.splitMap.hom S (fun i => Units.map (algebraMap R S).toMonoidHom (t i)) * _
  rw [← hv,map_mul,map_inv,mul_assoc,he,conjugated,mul_assoc]

variable [Algebra.FiniteType K C] {x : Null G} {m : Y.Point K}

theorem shift_minus (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj m n) (he : π.point m = (expPoint red x).val) :
    shift (fiber red π x).incl m ∈ minus π F w (fiber red π x).Coord := by
  let E := fiber red π x
  let z := shift E.incl m
  let b := E.incl.point E.scheme.generic
  have hk : π.point z = 1 := by
    have hb := (fiber_test red π x b).mp ⟨_,rfl⟩
    change π.point (conjugated m b * (base E.Coord m)⁻¹) = 1
    rw [conjugated,map_mul,map_mul,map_mul,map_inv,map_inv,point_base,he,hb,
      mul_inv_cancel_right,mul_inv_cancel]
  have hz := hπ.central _ _ hk
  obtain ⟨g,hg⟩ := move_conjugator (b := b) hc hz (by
    change conjugated m b = conjugated m b * (base E.Coord m)⁻¹ * _
    rw [inv_mul_cancel_right])
  refine ⟨hk,toral_commutator redY d hn hi ho hz ?_⟩
  intro a ha
  have h := commutator_eval redY n g ha
  rwa [hg,mul_inv_cancel_right] at h

omit [Algebra.FiniteType K A] in
theorem lift_minus (red : G.Reductive) (hπ : CentralIsogeny π)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (hc : IsConj m n)
    (he : π.point m = (expPoint red x).val) {z : Y.Point R} (hz : z ∈ minus π F w R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (e : R →ₐ[K] S),
      Function.Injective e ∧ ∃ v : (fiber red π x).scheme.Point S,
        Point.extend v.eval (shift (fiber red π x).incl m) = Point.extend e z := by
  obtain ⟨S,_,_,e,hf,b,hb⟩ := conjugate_minus hn hi hz
  have hk : π.point (Point.extend e z) = 1 := by
    change Point.extend e (π.point z) = _
    rw [show π.point z = 1 from hz.1,map_one]
  obtain ⟨g,hg⟩ := move_conjugator hc.symm (hπ.central _ _ hk) hb
  have hh := congrArg π.point hg
  rw [conjugated,map_mul,map_mul,map_mul,map_inv,point_base,he,hk,one_mul,
    mul_inv_eq_iff_eq_mul] at hh
  obtain ⟨v,hv⟩ := (fiber_test red π x g).mpr hh
  refine ⟨S,_,_,e,hf,v,?_⟩
  rw [shift_eval,hv,hg,mul_inv_cancel_right]

end PhaseTwo.ManuscriptOrbit.Translation
