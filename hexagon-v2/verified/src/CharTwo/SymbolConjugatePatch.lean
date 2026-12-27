import CharTwo.SymbolConjugateDensity
import CharTwo.SymbolCommonTranslate

/-!
# Common conjugates from parametrized open parts

Adjoin an inverse for the equation defining a principal open, and
use tensor products to parametrize its conjugates. Two such dense
families in a connected subgroup have a common rational point.
-/
namespace CharTwo.AffineGroup
open Algebra.TensorProduct Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H D : Subgroup (G.Point K)} {S T : Set (G.Point K)}

namespace Parametrized

theorem patch (hs : Parametrized S) (b : A) :
    Parametrized {x | x ∈ S ∧ x.eval b ≠ 0} := by
  obtain ⟨R,rR,aR,fR,p,hp⟩ := hs
  let I := Ideal.span ({C (p.eval b)*X - 1} : Set R[X])
  let q := Ideal.Quotient.mkₐ K I
  let j := q.comp CAlgHom
  let : Algebra.FiniteType K R[X] :=
    Algebra.FiniteType.trans fR (inferInstance : Algebra.FiniteType R R[X])
  refine ⟨R[X] ⧸ I,inferInstance,inferInstance,inferInstance,Point.extend j p,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨hg,hb⟩
    obtain ⟨f,rfl⟩ := (hp g).mp hg
    let u := eval₂AlgHom f (f (p.eval b))⁻¹ (fun _ => Commute.all _ _)
    have hu : I ≤ RingHom.ker u := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change u (C (p.eval b)*X - 1) = 0
      rw [map_sub,map_mul,map_one]
      simp only [u,eval₂AlgHom_apply,eval₂_C,eval₂_X]
      exact sub_eq_zero.mpr (mul_inv_cancel₀ hb)
    refine ⟨Ideal.Quotient.liftₐ I u hu,?_⟩
    apply Point.ext
    apply AlgHom.ext
    intro a
    change u (C (p.eval a)) = f (p.eval a)
    rw [show u = _ from rfl,eval₂AlgHom_apply,eval₂_C]
    rfl
  · rintro ⟨u,rfl⟩
    refine ⟨(hp _).mpr ⟨u.comp j,rfl⟩,?_⟩
    have he : q (C (p.eval b)*X - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have h := congrArg u he
    rw [map_sub,map_mul,map_one,map_sub,map_mul,map_one,map_zero,sub_eq_zero] at h
    exact left_ne_zero_of_mul (h ▸ (one_ne_zero : (1 : K) ≠ 0))

theorem conjugates (hs : Parametrized (H : Set (G.Point K))) (ht : Parametrized T) :
    Parametrized (conjugatesOf H T) := by
  obtain ⟨R,rR,aR,fR,p,hp⟩ := hs
  obtain ⟨D,rD,aD,fD,q,hq⟩ := ht
  let j : R →ₐ[K] R ⊗[K] D := includeLeft
  let k : D →ₐ[K] R ⊗[K] D := includeRight
  refine ⟨R ⊗[K] D,inferInstance,inferInstance,
    Algebra.FiniteType.trans fR (Algebra.FiniteType.baseChange R),
    (Point.extend j p)⁻¹ * Point.extend k q * Point.extend j p,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := (hp x).mp hx
    obtain ⟨v,rfl⟩ := (hq y).mp hy
    have hu : Point.extend (productMap u v) (Point.extend j p) = Point.extend u p :=
      Point.ext (AlgHom.ext fun _ => product_left u v _)
    have hv : Point.extend (productMap u v) (Point.extend k q) = Point.extend v q :=
      Point.ext (AlgHom.ext fun _ => product_right u v _)
    exact ⟨productMap u v,by rw [map_mul,map_mul,map_inv,hu,hv]⟩
  · rintro ⟨f,rfl⟩
    rw [map_mul,map_mul,map_inv]
    exact ⟨_,(hp _).mpr ⟨f.comp j,rfl⟩,_,(hq _).mpr ⟨f.comp k,rfl⟩,rfl⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem meet (hs : Parametrized S) (ht : Parametrized T)
    (hc : G.Connected (H : Set (G.Point K)))
    (hs' : ∀ a : A, (∀ x ∈ S, x.eval a = 0) ↔ ∀ x ∈ H, x.eval a = 0)
    (ht' : ∀ a : A, (∀ x ∈ T, x.eval a = 0) ↔ ∀ x ∈ H, x.eval a = 0) :
    ∃ x ∈ S, x ∈ T := by
  obtain ⟨R,rR,aR,fR,p,hp,he⟩ := hs.reduced
  obtain ⟨D,rD,aD,fD,q,hq,he'⟩ := ht.reduced
  let _ := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (H : Set (G.Point K))
  let _ : I.IsPrime := hc.prime
  obtain ⟨f,hf,hf'⟩ := point_quotient_injective p I fun a => (he a).trans (hs' a)
  obtain ⟨k,hk,hk'⟩ := point_quotient_injective q I fun a => (he' a).trans (ht' a)
  obtain ⟨u,v,huv⟩ := Vertex.common_point f k hf hk
  have hv : Point.extend u p = Point.extend v q := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.extend_eval,Point.extend_eval,← hf',← hk']
    exact DFunLike.congr_fun huv (Ideal.Quotient.mk I a)
  exact ⟨_,hp u,hv.symm ▸ hq v⟩

end Parametrized

theorem conjugatePatch_parametrized [Algebra.FiniteType K A]
    (hH : G.Closed (H : Set (G.Point K))) (hD : G.Closed (D : Set (G.Point K))) (b : A) :
    Parametrized (conjugatePatch H D b) := hH.parametrized.conjugates (hD.parametrized.patch b)

end
end CharTwo.AffineGroup
