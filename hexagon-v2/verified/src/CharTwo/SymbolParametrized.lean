import Mathlib.RingTheory.FiniteStability
import CharTwo.SymbolCascadeGeometry
import CharTwo.VertexDensePoints
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite type parametrizations of sets of group elements

The class of images of finite type affine schemes is closed under
taking products. It contains every closed subset and the image of
each polynomial group parameter.
-/
namespace CharTwo.AffineGroup
open Algebra.TensorProduct Polynomial
open scoped Pointwise TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {S T : Set (G.Point K)} {F : G.Flag} {i : F.P}

def Parametrized (S : Set (G.Point K)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
    (p : G.Point R), ∀ g, g ∈ S ↔ ∃ f : R →ₐ[K] K, Point.extend f p = g

theorem Closed.parametrized [Algebra.FiniteType K A] (h : G.Closed S) : Parametrized S := by
  let x : S → G.Point K := Subtype.val
  let q := Vertex.Family.pull x
  let p : G.Point q.range := Vertex.Family.lift x le_rfl
  refine ⟨q.range,inferInstance,inferInstance,
    Algebra.FiniteType.of_surjective _ q.rangeRestrict_surjective,p,fun g => ⟨fun hg => ?_,?_⟩⟩
  · exact ⟨Vertex.Family.eval q.range ⟨g,hg⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    exact Vertex.Family.closed h (fun i => i.property) f

theorem Parametrized.one (G : AffineGroup K A) : Parametrized ({1} : Set (G.Point K)) := by
  refine ⟨K,inferInstance,inferInstance,inferInstance,1,fun g => ⟨?_,?_⟩⟩
  · intro h
    exact ⟨AlgHom.id _ _,(map_one _).trans (Set.mem_singleton_iff.mp h).symm⟩
  · rintro ⟨f,rfl⟩
    exact Set.mem_singleton_iff.mpr (map_one _)

theorem Flag.Parameter.parametrized [Infinite K] (p : F.Parameter i) :
    Parametrized (Set.range p.u) := by
  refine ⟨K[X],inferInstance,inferInstance,inferInstance,p.path,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Arc.atScalar K x,p.path_at x⟩
  · rintro ⟨f,rfl⟩
    have he : f = Arc.atScalar K (f X) := by
      apply Polynomial.algHom_ext
      rw [Arc.atScalar_eval,eval_X,Algebra.algebraMap_self_apply]
    exact ⟨f X,(p.path_at _).symm.trans (congrArg (fun v => Point.extend v p.path) he.symm)⟩

theorem Parametrized.mul (hs : Parametrized S) (ht : Parametrized T) :
    Parametrized (S*T) := by
  obtain ⟨R,rR,aR,fR,p,hp⟩ := hs
  obtain ⟨D,rD,aD,fD,q,hq⟩ := ht
  let j : R →ₐ[K] R ⊗[K] D := includeLeft
  let k : D →ₐ[K] R ⊗[K] D := includeRight
  refine ⟨R ⊗[K] D,inferInstance,inferInstance,Algebra.FiniteType.trans fR (Algebra.FiniteType.baseChange R),Point.extend j p * Point.extend k q,
    fun g => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := (hp x).mp hx
    obtain ⟨v,rfl⟩ := (hq y).mp hy
    refine ⟨productMap u v,?_⟩
    rw [map_mul]
    exact congrArg₂ (· * ·) (Point.ext (AlgHom.ext fun _ => product_left u v _))
      (Point.ext (AlgHom.ext fun _ => product_right u v _))
  · rintro ⟨f,rfl⟩
    rw [map_mul]
    exact ⟨_,(hp _).mpr ⟨f.comp j,rfl⟩,_,(hq _).mpr ⟨f.comp k,rfl⟩,rfl⟩

end
end CharTwo.AffineGroup
