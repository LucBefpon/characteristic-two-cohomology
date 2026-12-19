import CharTwo.VertexCharacters
import CharTwo.SymbolRegular
import CharTwo.TensorCoefficients
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Common points of dominant affine maps

Two finite-type algebras containing a common domain have points agreeing
on that domain. Pass to prime quotients over zero, tensor the resulting
fields over the fraction field, and specialize the finitely generated
algebra of coordinates by the weak Nullstellensatz.
-/

noncomputable section
namespace CharTwo.Vertex

open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]

theorem range_fg [Algebra.FiniteType K B] (f : B →ₐ[K] C) : f.range.FG :=
  (Subalgebra.fg_iff_finiteType _).mpr (Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective)

theorem specialize_pair [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {T : Type} [CommRing T] [Nontrivial T] [Algebra K T] {f : A →ₐ[K] B} {g : A →ₐ[K] C}
    (p : B →ₐ[K] T) (q : C →ₐ[K] T) (h : ∀ a, p (f a) = q (g a)) :
    ∃ (x : B →ₐ[K] K) (y : C →ₐ[K] K), x.comp f = y.comp g := by
  let S := p.range ⊔ q.range
  have : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType S).mp
    ((range_fg p).sup (range_fg q))
  let u := p.codRestrict S (fun b => (le_sup_left : p.range ≤ S) ⟨b,rfl⟩)
  let v := q.codRestrict S (fun c => (le_sup_right : q.range ≤ S) ⟨c,rfl⟩)
  obtain ⟨I,hI⟩ := Ideal.exists_maximal S
  obtain ⟨z,_⟩ := maximal_character K I
  exact ⟨z.comp u,z.comp v,AlgHom.ext (fun a => congrArg z (show u (f a) = v (g a) from
    Subtype.ext (h a)))⟩

variable [IsDomain A]

theorem point_over_zero (f : A →ₐ[K] B) (hf : Function.Injective f) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (p : B →ₐ[K] L),
      Function.Injective (p.comp f) := by
  let S := (nonZeroDivisors A).map f
  have h : Disjoint (↑(⊥ : Ideal B) : Set B) (↑S : Set B) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨a,ha,rfl⟩
    exact nonZeroDivisors.ne_zero ha (hf ((Ideal.mem_bot.mp hx).trans (map_zero f).symm))
  obtain ⟨I,hI,_,hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S h
  let T := B ⧸ I
  let p := Ideal.Quotient.mkₐ K I
  have hp : Function.Injective (p.comp f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
  let L := FractionRing T
  exact ⟨L,inferInstance,inferInstance,(IsScalarTower.toAlgHom K T L).comp p,
    (IsFractionRing.injective T L).comp hp⟩

theorem tensor_nontrivial {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] : Nontrivial (E ⊗[F] L) := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
  refine ⟨1,0,fun h => ?_⟩
  rw [one_def] at h
  have he := congrArg (slice u) h
  rw [slice_tmul,hu,one_smul,map_zero] at he
  exact one_ne_zero he

theorem common_point [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    (f : A →ₐ[K] B) (g : A →ₐ[K] C) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (x : B →ₐ[K] K) (y : C →ₐ[K] K), x.comp f = y.comp g := by
  obtain ⟨E,hE,e,p,hp⟩ := point_over_zero f hf
  obtain ⟨L,hL,l,q,hq⟩ := point_over_zero g hg
  let F := FractionRing A
  let j : F →+* E := IsFractionRing.lift (g := (p.comp f).toRingHom) hp
  let k : F →+* L := IsFractionRing.lift (g := (q.comp g).toRingHom) hq
  let := j.toAlgebra
  let := k.toAlgebra
  have he (a : A) : algebraMap F E (algebraMap A F a) = p (f a) :=
    IsFractionRing.lift_algebraMap (g := (p.comp f).toRingHom) hp a
  have hl (a : A) : algebraMap F L (algebraMap A F a) = q (g a) :=
    IsFractionRing.lift_algebraMap (g := (q.comp g).toRingHom) hq a
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A F,he,AlgHom.commutes,AlgHom.commutes]
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A F,hl,AlgHom.commutes,AlgHom.commutes]
  let u : E →ₐ[F] E ⊗[F] L := includeLeft
  let v : L →ₐ[F] E ⊗[F] L := includeRight
  have : Nontrivial (E ⊗[F] L) := tensor_nontrivial
  apply specialize_pair ((u.restrictScalars K).comp p) ((v.restrictScalars K).comp q)
  intro a
  change u (p (f a)) = v (q (g a))
  rw [← he,← hl,AlgHom.commutes,AlgHom.commutes]

end CharTwo.Vertex
