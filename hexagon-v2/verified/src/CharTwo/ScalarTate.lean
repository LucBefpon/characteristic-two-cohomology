import CharTwo.ScalarDescent
import CharTwo.ScalarReductive
import CharTwo.GroupCohomology

/-!
# Scalar extension of the inversion Tate algebra and filtration

The coefficients of a fixed representative are fixed. Coefficients
also take an additive transfer to the transfer of the corresponding
coefficient. The same argument descends the order condition on
representatives, after identifying the identity ideals.
-/
namespace CharTwo
open Symbol Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace Scalar
variable (K L A : Type) [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]

abbrev incl : A →+* L ⊗[K] A :=
  (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toRingHom

theorem incl_apply (a : A) : incl K L A a = (1 : L) ⊗ₜ[K] a := rfl

theorem Extends.field : Extends K L (algebraMap K L) :=
  ⟨Algebra.TensorProduct.rid K L L,fun k => by
    rw [Algebra.TensorProduct.rid_tmul,Algebra.algebraMap_eq_smul_one]⟩

namespace Extends
variable {K L A} {B : Type} [CommRing B] [Algebra L B]
    {i : A →+* B} (h : Extends K L i) {s : A →ₐ[K] A} {t : B →ₐ[L] B}
    (he : ∀ a, i (s.toRingHom a) = t.toRingHom (i a))

include h

theorem fixed : Extends K L (mapFixed i he) := by
  refine h.subalgebra (Inversion.fixedIncl s) (Inversion.fixedIncl t)
    (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h) (fun _ => rfl) ?_
  intro u d
  refine ⟨⟨h.part u d.val,?_⟩,rfl⟩
  change s (h.part u d.val) = h.part u d.val
  rw [← h.part_natural h s t (fun a => (he a).symm),show t d.val = d.val from d.property]

theorem part_fixed (u : L →ₗ[K] K) (d : fixedRing t.toRingHom) :
    ((h.fixed he).part u d).val = h.part u d.val :=
  ((h.fixed he).part_natural h (Inversion.fixedIncl s) (Inversion.fixedIncl t)
    (fun _ => rfl) u d).symm

theorem tate : Extends K L (mapTate i he) := by
  refine (h.fixed he).quotient (clsAlg K s.toRingHom) (clsAlg L t.toRingHom)
    (cls_surjective _) (cls_surjective _) (fun _ => rfl) ?_
  intro u d hd
  obtain ⟨y,hy⟩ := (cls_eq_zero_iff d).mp hd
  apply (cls_eq_zero_iff _).mpr
  refine ⟨h.part u y,?_⟩
  rw [h.part_fixed,← hy,map_add]
  change h.part u y + s (h.part u y) = h.part u y + h.part u (t y)
  rw [h.part_natural h s t (fun a => (he a).symm)]

theorem part_cls (u : L →ₗ[K] K) (d : fixedRing t.toRingHom) :
    (h.tate he).part u (cls _ d) = cls _ ((h.fixed he).part u d) :=
  (h.fixed he).part_natural (h.tate he) (clsAlg K s.toRingHom) (clsAlg L t.toRingHom)
    (fun _ => rfl) u d

theorem filtration {m : Ideal A} {n : Ideal B} (hm : m.map i = n) (q : ℕ) :
    (F s.toRingHom m q).map (mapTate i he) = F t.toRingHom n q := by
  subst n
  refine (h.tate he).ideal_eq (fun _ hx => mapTate_mem_F i he
    (fun _ ha => Ideal.mem_map_of_mem _ ha) hx) ?_
  rintro _ ⟨d,hd,rfl⟩ u
  rw [h.part_cls]
  apply cls_mem_F
  rw [h.part_fixed]
  exact h.part_mem u (by rwa [Ideal.map_pow])

end Extends
end Scalar

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L]

theorem extendField_m : G.m.map (Scalar.incl K L A) = (G.extendField L).m := by
  let h := Scalar.Extends.original K L A
  apply h.ideal_eq
  · intro a ha
    rw [mem_m] at ha ⊢
    rw [Scalar.incl_apply,G.extendField_ε,ha,map_zero]
  intro x hx u
  rw [mem_m] at hx ⊢
  rw [← h.part_natural (Scalar.Extends.field K L) G.ε (G.extendField L).ε
    (G.extendField_ε L),hx,map_zero]

theorem extendField_pow (q : ℕ) :
    (G.m ^ q).map (Scalar.incl K L A) = (G.extendField L).m ^ q := by
  rw [Ideal.map_pow,G.extendField_m]

theorem extendField_inv (a : A) :
    Scalar.incl K L A (G.σ.toRingHom a) = (G.extendField L).σ.toRingHom (Scalar.incl K L A a) :=
  (G.extendField_σ L a).symm

def scalarFixed : fixedRing G.σ.toRingHom →+* fixedRing (G.extendField L).σ.toRingHom :=
  mapFixed (Scalar.incl K L A) (G.extendField_inv L)

def scalarT : G.T →+* (G.extendField L).T :=
  mapTate (Scalar.incl K L A) (G.extendField_inv L)

theorem scalarT_cls (a : fixedRing G.σ.toRingHom) :
    G.scalarT L (cls _ a) = cls _ (G.scalarFixed L a) := rfl

theorem scalarFixed_val (a : fixedRing G.σ.toRingHom) :
    (G.scalarFixed L a).val = (1 : L) ⊗ₜ[K] a.val := rfl

theorem scalarT_extends : Scalar.Extends K L (G.scalarT L) :=
  (Scalar.Extends.original K L A).tate (G.extendField_inv L)

theorem scalarT_F (q : ℕ) : (G.F q).map (G.scalarT L) = (G.extendField L).F q :=
  (Scalar.Extends.original K L A).filtration (G.extendField_inv L) (G.extendField_m L) q

def extendT : L ⊗[K] G.T ≃ₐ[L] (G.extendField L).T := (G.scalarT_extends L).equiv

theorem extendT_one (x : G.T) : G.extendT L ((1 : L) ⊗ₜ[K] x) = G.scalarT L x :=
  (G.scalarT_extends L).equiv_one x

theorem extendT_cls (c : L) (a : fixedRing G.σ.toRingHom) :
    G.extendT L (c ⊗ₜ[K] cls _ a) = c • cls _ (G.scalarFixed L a) :=
  (G.scalarT_extends L).equiv_tmul c (cls _ a)

end AffineGroup
end
end CharTwo
