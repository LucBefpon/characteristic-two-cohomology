import PhaseTwo.UpperFieldPairClosure

/-! # Descent of the multiplication map of two subgroup schemes -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)

theorem pair_extends :
    Scalar.Extends K L (Scalar.tensor K L C B).toRingHom :=
  CoverHopf.tensor_extends (Scalar.Extends.original K L C) (Scalar.Extends.original K L B)

theorem pair_scalar (a : A) :
    pairPull (f.scalarExtension L) (v.scalarExtension L) (Scalar.incl K L A a) =
      Scalar.tensor K L C B (pairPull f v a) := by
  rw [pairPull,pairPull,AlgHom.comp_apply,AlgHom.comp_apply,Scalar.incl_apply,G.extendField_Δ]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [Scalar.tensor_tmul,map_tmul,map_tmul,Scalar.tensor_tmul,
      f.scalarExtension_pull,v.scalarExtension_pull]

include p

theorem Decomposes.ground_surjective : Function.Surjective (pairPull f v) := by
  let h := Scalar.Extends.original K L A
  let b := pair_extends (K := K) (L := L) (B := B) (C := C)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  intro x
  obtain ⟨y,hy⟩ := p.surjective ((Scalar.tensor K L C B).toRingHom x)
  refine ⟨h.part u y,?_⟩
  rw [← h.part_natural b _ _ pair_scalar,hy,b.part_apply,hu,one_smul]

theorem Decomposes.ground_ideal :
    (RingHom.ker (pairPull f v).toRingHom).map (Scalar.incl K L A) = Hull.ideal E := by
  let h := Scalar.Extends.original K L A
  let b := pair_extends (K := K) (L := L) (B := B) (C := C)
  rw [← p.kernel]
  apply h.ideal_eq
  · intro a ha
    change pairPull (f.scalarExtension L) (v.scalarExtension L) _ = 0
    rw [pair_scalar,show pairPull f v a = 0 from ha,map_zero]
  intro x hx u
  change pairPull f v (h.part u x) = 0
  rw [← h.part_natural b _ _ pair_scalar,
    show pairPull (f.scalarExtension L) (v.scalarExtension L) x = 0 from hx,map_zero]

def Decomposes.subgroup : G.SubgroupEquations := descend p.ground_ideal

theorem Decomposes.base (S : Type) [CommRing S] [Algebra L S] :
    ((p.subgroup.incl.scalarExtension L).point (R := S)).range =
      ((Hull.incl E).point (R := S)).range := descend_extension p.ground_ideal S

end PhaseTwo.UpperField
