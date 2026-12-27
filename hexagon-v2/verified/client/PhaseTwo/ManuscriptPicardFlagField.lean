import PhaseTwo.ManuscriptPicardFlagSpecialize

/-!
# Comparing two geometric points over the same generic point

Take a common field of definition over the fraction field of the
base. The one-flag condition is invariant under conjugation and can
be reflected along any extension of fields.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

variable {E : Type} [Field E] [Algebra K E]

omit [Algebra K L] [Algebra K E] in
theorem joint_over {F : Type} [Field F] (u : F →+* L) (v : F →+* E) :
    ∃ (M : Type) (_ : Field M) (a : L →+* M) (b : E →+* M), ∀ x, a (u x) = b (v x) := by
  let := u.toAlgebra
  let := v.toAlgebra
  let : Nontrivial (L ⊗[F] E) := (up_injective (K := F) (A := E) L).nontrivial
  obtain ⟨P,hP⟩ := Ideal.exists_maximal (L ⊗[F] E)
  let := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  refine ⟨_,inferInstance,q.comp (includeLeft : L →ₐ[F] L ⊗[F] E).toRingHom,
    q.comp (includeRight : E →ₐ[F] L ⊗[F] E).toRingHom,fun x => ?_⟩
  exact congrArg q (((includeLeft : L →ₐ[F] L ⊗[F] E).commutes x).trans
    ((includeRight : E →ₐ[F] L ⊗[F] E).commutes x).symm)

theorem joint [IsDomain R] {u : R →ₐ[K] L} {v : R →ₐ[K] E} (hu : Function.Injective u)
    (hv : Function.Injective v) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M)
      (a : L →ₐ[K] M) (b : E →ₐ[K] M), ∀ x, a (u x) = b (v x) := by
  let f : FractionRing R →+* L := IsFractionRing.lift (g := u.toRingHom) hu
  let g : FractionRing R →+* E := IsFractionRing.lift (g := v.toRingHom) hv
  obtain ⟨M,_,a,b,h⟩ := joint_over f g
  have he (x : R) : a (u x) = b (v x) := by
    have h₁ := h (algebraMap R (FractionRing R) x)
    unfold f g at h₁
    rw [IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap] at h₁
    exact h₁
  let : Algebra K M := (a.comp (algebraMap K L)).toAlgebra
  refine ⟨M,_,_,{ __ := a, commutes' _ := rfl },{ __ := b, commutes' := ?_ },he⟩
  intro c
  have ht := he (algebraMap K R c)
  rw [u.commutes,v.commutes] at ht
  exact ht.symm

theorem Fibre.reflect {x : G.Point L} (f : L →ₐ[K] E) (hj : j.ClosedImmersion)
    (d : Fibre i j (Point.extend f x)) : Fibre i j x := by
  intro g h hg hh
  apply range_reflect hj (jet_injective f.injective)
  rw [map_mul,map_inv]
  have h₁ := hg.extend (jet f)
  have h₂ := hh.extend (jet f)
  rw [show constant K L = scalar K from rfl,point_scalar] at h₁ h₂
  exact d _ _ h₁ h₂

theorem Fibre.conjugate {x : G.Point L} (d : Fibre i j x) (a : G.Point L) :
    Fibre i j (a*x*a⁻¹) := by
  intro g h hg hh
  let b := Point.extend (constant K L) a
  have h₁ (k : G.Point (Trunc L 2)) (hk : Admits i (Point.extend (constant K L) (a*x*a⁻¹)) k) :
      Admits i (Point.extend (constant K L) x) (b⁻¹*k) := by
    unfold Admits at hk ⊢
    rw [map_mul,map_mul,map_inv] at hk
    rw [show (b⁻¹*k)⁻¹*Point.extend (constant K L) x*(b⁻¹*k) =
      k⁻¹*(b*Point.extend (constant K L) x*b⁻¹)*k by group]
    exact hk
  have he := d _ _ (h₁ _ hg) (h₁ _ hh)
  rwa [show (b⁻¹*g)⁻¹*(b⁻¹*h) = g⁻¹*h by group] at he

theorem Standard.change [Algebra.FiniteType K A] [IsAlgClosed L] {x : G.Point L}
    (h : Standard i j (Point.extend (constant K L) x))
    (hi : i.ClosedImmersion) (hj : j.ClosedImmersion) (f : L →ₐ[K] E) :
    Fibre i j (Point.extend f x) := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact Standard.fibre (h.extend (R := E) hi hj)

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
