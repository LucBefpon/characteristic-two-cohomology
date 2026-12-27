import CharTwo.VertexOrbitOpenGeneric
import CharTwo.VertexCommonPoint
import CharTwo.LocalGoingDown

/-! # The image of a dominant affine map contains a principal open -/

namespace PhaseTwo.SplitOpen
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]
    {B : Type} [CommRing B] [Algebra L B]

open OrbitOpen

omit [Algebra L A] [Algebra L B] in
theorem proper_free [Algebra A B] [Nontrivial B] [Module.Free A B] (p : Ideal A) (hp : p ≠ ⊤) :
    p.map (algebraMap A B) ≠ ⊤ := by
  classical
  let b := Module.Free.chooseBasis A B
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex A B) := by
    by_contra! hi
    exact one_ne_zero (b.repr.injective (Subsingleton.elim _ _))
  intro h
  have he := Local.coord_mem_map b p (b i) i (by rw [h]; exact trivial)
  rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl] at he
  exact hp (Ideal.eq_top_of_isUnit_mem _ he isUnit_one)

theorem proper_on [IsDomain B] {f : A →ₐ[L] B} {s : A}
    (hf : FreeOn f s) (hn : f s ≠ 0) (p : Ideal A) [hp : p.IsPrime] (hs : s ∉ p) :
    p.map f ≠ ⊤ := by
  let S := Localization.Away s
  let T := Localization.Away (f s)
  let := (away f s).toAlgebra
  let : Module.Free S T := hf
  let : Nontrivial T := (OrbitOpen.away_injective hn).nontrivial
  let l := algebraMap A S
  let m := algebraMap B T
  let p' := p.map l
  have hdis := (Ideal.disjoint_powers_iff_notMem s hp.isRadical).mpr hs
  have hp' : p'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers s) S p hp hdis
  have hcomm : (algebraMap S T).comp l = m.comp f.toRingHom := RingHom.ext (away_apply f s)
  have hmap : p'.map (algebraMap S T) = (p.map f).map m := by
    unfold p'
    rw [Ideal.map_map,hcomm]
    exact (Ideal.map_map f.toRingHom m).symm
  intro h
  exact proper_free (B := T) p' hp'.ne_top (hmap.trans (by rw [h,Ideal.map_top]))

variable [IsAlgClosed L] [Algebra.FiniteType L B]

theorem domain_image [IsDomain B] (f : A →ₐ[L] B) (hi : Function.Injective f) :
    ∃ s : A, s ≠ 0 ∧ ∀ x : A →ₐ[L] L, x s ≠ 0 → ∃ y : B →ₐ[L] L, y.comp f = x := by
  obtain ⟨s,hs,hf⟩ := generic_free f hi
  refine ⟨s,hs,fun x hx => ?_⟩
  let p := RingHom.ker x
  let : p.IsPrime := RingHom.ker_isPrime _
  have hp := proper_on hf ((map_ne_zero_iff _ hi).mpr hs) p hx
  obtain ⟨Q,hQ,hpq⟩ := Ideal.exists_le_maximal _ hp
  obtain ⟨y,hy⟩ := Vertex.maximal_character L Q
  refine ⟨y,AlgHom.ext fun a => ?_⟩
  have hm : a - algebraMap L A (x a) ∈ p := by
    change x (a - algebraMap L A (x a)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hz : f (a - algebraMap L A (x a)) ∈ RingHom.ker y :=
    hy.symm ▸ hpq (Ideal.mem_map_of_mem f hm)
  change y (f (a - algebraMap L A (x a))) = 0 at hz
  rwa [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,
    Algebra.algebraMap_self_apply,sub_eq_zero] at hz

/-- No reducedness or irreducibility of the parameter scheme is needed. -/
theorem image [IsDomain A] (f : A →ₐ[L] B) (hi : Function.Injective f) :
    ∃ s : A, s ≠ 0 ∧ ∀ x : A →ₐ[L] L, x s ≠ 0 → ∃ y : B →ₐ[L] L, y.comp f = x := by
  obtain ⟨E,_,_,p,hp⟩ := Vertex.point_over_zero f hi
  let : Algebra.FiniteType L p.range := Algebra.FiniteType.of_surjective _ p.rangeRestrict_surjective
  have hin : Function.Injective (p.rangeRestrict.comp f) :=
    fun _ _ h => hp (congrArg Subtype.val h)
  obtain ⟨s,hs,h⟩ := domain_image _ hin
  refine ⟨s,hs,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := h x hx
  exact ⟨y.comp p.rangeRestrict,hy⟩

end
end PhaseTwo.SplitOpen
