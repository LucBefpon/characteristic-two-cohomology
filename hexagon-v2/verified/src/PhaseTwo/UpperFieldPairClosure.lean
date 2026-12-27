import PhaseTwo.UpperFieldPair

/-! # Representing a closed product using the generic point of its hull -/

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
    {E : Subgroup (G.Point K)} (p : Decomposes f v E)

include p

theorem Decomposes.cancel {u w : C ⊗[K] B →ₐ[K] S}
    (h : u.comp (pairPull f v) = w.comp (pairPull f v)) : u = w := by
  have he := p.unique S (pairFirst u) (pairFirst w) (pairSecond u) (pairSecond w)
    (by rw [pair_point,pair_point,h])
  exact pair_ext he.1 he.2

theorem Decomposes.retract :
    ∃ (e : C ⊗[K] B →ₐ[K] Hull.Coord E) (q : Hull.Coord E →ₐ[K] C ⊗[K] B),
      e.comp (pairPull f v) = (Hull.incl E).pull ∧
      q.comp (Hull.incl E).pull = pairPull f v := by
  obtain ⟨x,u,hxu⟩ := (p.image (Hull.Coord E) ((Hull.incl E).point (Hull.scheme E).generic)).mp
    ⟨_,rfl⟩
  let i := AlgHom.id K (C ⊗[K] B)
  obtain ⟨z,hz⟩ := (p.image (C ⊗[K] B) _).mpr
    ⟨pairFirst i,pairSecond i,pair_point f v i⟩
  refine ⟨productMap x.eval u.eval,z.eval,AlgHom.ext fun a => ?_,congrArg Point.eval hz⟩
  rw [AlgHom.comp_apply,pair_eval,hxu]
  rfl

theorem Decomposes.surjective : Function.Surjective (pairPull f v) := by
  obtain ⟨e,q,he,hq⟩ := p.retract
  have h : q.comp e = AlgHom.id K _ :=
    p.cancel (by rw [AlgHom.comp_assoc,he,hq,AlgHom.id_comp])
  intro a
  obtain ⟨r,hr⟩ := Hull.onto E (e a)
  change (Hull.incl E).pull r = e a at hr
  exact ⟨r,by rw [← hq,AlgHom.comp_apply,hr]; exact DFunLike.congr_fun h a⟩

theorem Decomposes.kernel :
    RingHom.ker (pairPull f v).toRingHom = Hull.ideal E := by
  obtain ⟨e,q,he,hq⟩ := p.retract
  apply Ideal.ext
  intro a
  change pairPull f v a = 0 ↔ ∀ x ∈ E, x.eval a = 0
  rw [← Hull.zero_iff]
  change _ ↔ (Hull.incl E).pull a = 0
  constructor
  · intro ha
    rw [← he,AlgHom.comp_apply,ha,map_zero]
  intro ha
  rw [← hq,AlgHom.comp_apply,ha,map_zero]

end PhaseTwo.UpperField
