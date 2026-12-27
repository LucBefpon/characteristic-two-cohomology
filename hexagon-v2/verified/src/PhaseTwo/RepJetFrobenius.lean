import PhaseTwo.RepJetPushout

/-!
# Relative Frobenius as a universal square
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open _root_.PhaseTwo.Branch
open scoped TensorProduct

structure FrobSquare {T : Type} [CommRing T] [Algebra K T]
    (f : R →ₐ[K] S) (i : R →ₐ[K] T) (j : S →+* T) (h : T →ₐ[K] S) : Prop where
  left : ∀ r, h (i r) = f r
  right : ∀ s, h (j s) = s^2
  agree : ∀ r, j (f r) = (i r)^2
  lift : ∀ {D : Type} [CommRing D] [Algebra K D] (a : R →ₐ[K] D) (b : S →+* D),
    (∀ r, b (f r) = (a r)^2) → ∃ t : T →ₐ[K] D,
      (∀ r, t (i r) = a r) ∧ ∀ s, t (j s) = b s
  ext : ∀ {D : Type} [CommRing D] [Algebra K D] {u v : T →ₐ[K] D},
    (∀ r, u (i r) = v (i r)) → (∀ s, u (j s) = v (j s)) → u = v

theorem frob_square [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] [Nontrivial R] [Nontrivial S] (f : R →ₐ[K] S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : IsNoetherianRing T)
      (i : R →ₐ[K] T) (j : S →+* T) (h : T →ₐ[K] S), FrobSquare f i j h := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  let := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨T,_,_,i,j,P⟩ := finite_pushout f.toRingHom (Normalization.finite_power K 1)
  have hp (r : R) : j (f r) = (i r)^2 := (P.agree r).trans (map_pow i r 2)
  let := (i.comp (algebraMap K R)).toAlgebra
  let l : R →ₐ[K] T := { i with commutes' := fun _ => rfl }
  obtain ⟨h,hl,hr⟩ := P.lift f.toRingHom (frobenius S 2) (fun r => (map_pow f r 2).symm)
  let k : T →ₐ[K] S := { h with commutes' := fun x =>
    (hl (algebraMap K R x)).trans (f.commutes x) }
  refine ⟨T,inferInstance,inferInstance,inferInstance,l,j,k,hl,hr,hp,?_,?_⟩
  · intro D _ _ a b he
    obtain ⟨q,hq,hq'⟩ := P.lift a.toRingHom b (fun r => (he r).trans (map_pow a r 2).symm)
    exact ⟨{ q with commutes' := fun x =>
      (hq (algebraMap K R x)).trans (a.commutes x) },hq,hq'⟩
  intro D _ _ u v hu hv
  apply AlgHom.ext
  intro x
  have he := DFunLike.congr_fun (P.ext (u := u.toRingHom) (v := v.toRingHom) hu hv) x
  exact he


end PhaseTwo.Rep
