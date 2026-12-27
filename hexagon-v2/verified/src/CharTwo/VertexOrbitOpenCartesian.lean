import CharTwo.VertexOrbitOpenDescent

/-!
# The actual fibre product over a test point of the open image

The affine pullback along an arbitrary test point of the open orbit
provides a faithfully flat finitely presented algebra admitting a lift,
with the universal property of the fibre product.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

structure Cartesian (i : B →ₐ[K] A) (p : B →ₐ[K] S)
    (u : S →ₐ[K] T) (v : A →ₐ[K] T) : Prop where
  square : u.comp p = v.comp i
  lift : ∀ {W : Type} [CommRing W] [Algebra K W] (l : S →ₐ[K] W) (r : A →ₐ[K] W),
    l.comp p = r.comp i → ∃! f : T →ₐ[K] W, f.comp u = l ∧ f.comp v = r

section
open Algebra.TensorProduct

theorem cartesian_of_tensor (i : B →ₐ[K] A) (p : B →ₐ[K] S) :
    letI := i.toAlgebra
    letI := p.toAlgebra
    letI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
    letI : IsScalarTower K B S := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
    Cartesian i p
      ((includeLeft (R := B) (S := B) (A := S) (B := A)).restrictScalars K)
      ((includeRight (R := B) (A := S) (B := A)).restrictScalars K) := by
  let := i.toAlgebra
  let := p.toAlgebra
  let : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let : IsScalarTower K B S := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
  let u : S →ₐ[B] S ⊗[B] A := includeLeft
  let v : A →ₐ[B] S ⊗[B] A := includeRight
  refine ⟨AlgHom.ext (fun b => (u.commutes b).trans (v.commutes b).symm),?_⟩
  intro W _ _ l r he
  let := (l.comp p).toAlgebra
  let : IsScalarTower K B W := IsScalarTower.of_algebraMap_eq fun k =>
    ((l.comp p).commutes k).symm
  let l' : S →ₐ[B] W := { l.toRingHom with commutes' := fun _ => rfl }
  let r' : A →ₐ[B] W := { r.toRingHom with commutes' := fun b => DFunLike.congr_fun he.symm b }
  let f := Algebra.TensorProduct.lift l' r' (fun _ _ => Commute.all _ _)
  have hf (s : S) (a : A) : f (s ⊗ₜ[B] a) = l s * r a := lift_tmul _ _ _ _ _
  refine ⟨f.restrictScalars K,⟨?_,?_⟩,?_⟩
  · exact AlgHom.ext fun s => (hf s 1).trans (by rw [map_one,mul_one])
  · exact AlgHom.ext fun a => (hf 1 a).trans (by rw [map_one,one_mul])
  rintro g ⟨hl,hr⟩
  apply AlgHom.ext
  intro z
  change g z = f z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | tmul s a =>
    rw [hf]
    have e : s ⊗ₜ[B] a = u s * v a := by
      change _ = (s ⊗ₜ[B] (1 : A)) * ((1 : S) ⊗ₜ[B] a)
      rw [tmul_mul_tmul,mul_one,one_mul]
    rw [e,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hl s) (DFunLike.congr_fun hr a)

theorem exists_cartesian [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    {i : B →ₐ[K] A} {p : B →ₐ[K] S} (hi : Function.Injective i) (h : Covers i (charts i))
    (hp : Covers p (charts i)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : S →ₐ[K] T) (v : A →ₐ[K] T),
      Fppf u.toRingHom ∧ Cartesian i p u v := by
  let := i.toAlgebra
  let := p.toAlgebra
  let : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let : IsScalarTower K B S := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
  exact ⟨S ⊗[B] A,inferInstance,inferInstance,_,_,fppf_change hi h hp,cartesian_of_tensor i p⟩

end

def LocallyLifts (i : B →ₐ[K] A) (p : B →ₐ[K] S) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : S →ₐ[K] T) (v : A →ₐ[K] T),
    Fppf u.toRingHom ∧ u.comp p = v.comp i

theorem lifts_iff [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    {i : B →ₐ[K] A} (hi : Function.Injective i) (h : Covers i (charts i)) (p : B →ₐ[K] S) :
    LocallyLifts i p ↔ Covers p (charts i) := by
  constructor
  · rintro ⟨T,_,_,u,v,hu,he⟩
    exact hu.detect (he.symm ▸ h.comp v)
  intro hp
  obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h hp
  exact ⟨T,_,_,u,v,hu,hv.square⟩

end
end CharTwo.OrbitOpen
