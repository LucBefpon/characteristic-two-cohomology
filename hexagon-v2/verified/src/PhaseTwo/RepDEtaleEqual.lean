import PhaseTwo.RepDEtaleChange

/-!
# Faithful descent of the solution to a lifting problem

The two scalar maps to the double overlap may induce different field
structures. Existence and uniqueness of a nilpotent lift only require
one such field structure on the test ring.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [CommRing S] [CommRing T]

open _root_.PhaseTwo.Clauses
open Algebra.TensorProduct
variable (L : Type) [Field L] [Algebra K L]

open _root_.PhaseTwo.Etale
variable {f : A →ₐ[K] B} [Algebra K R] [Algebra K S] [Algebra K T]

variable {U : Type} [CommRing U] [Algebra K U]
    {i : R →ₐ[K] T} {z : R →ₐ[K] S} {j : S →ₐ[K] U} {w : T →ₐ[K] U}

theorem compatible_descent (h : FaithfullyFlat i.toRingHom) (p : B →ₐ[K] T)
    (hp : Compatible i p) : ∃ b : B →ₐ[K] R, i.comp b = p := by
  let := i.toAlgebra
  let : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let W := T ⊗[R] T
  let u : T →ₐ[K] W :=
    (includeLeft (R := R) (S := R) (A := T) (B := T)).restrictScalars K
  let v : T →ₐ[K] W :=
    (includeRight (R := R) (A := T) (B := T)).restrictScalars K
  have hu : u.comp i = v.comp i := by
    apply AlgHom.ext
    intro r
    exact ((includeLeft (R := R) (S := R) (A := T) (B := T)).commutes r).trans
      ((includeRight (R := R) (A := T) (B := T)).commutes r).symm
  have hi : Faithful R T := h
  have he : ∀ b, p b ∈ i.range := fun b => OrbitOpen.Pure.equalizer hi.pure (p b)
    (DFunLike.congr_fun (hp u v hu) b)
  let e := AlgEquiv.ofInjective i (OrbitOpen.Pure.injective hi.pure)
  refine ⟨e.symm.toAlgHom.comp (p.codRestrict i.range he),AlgHom.ext fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨p b,he b⟩)

theorem extension_square_inj {w : L ⊗[K] R →ₐ[K] U}
    (h : Cartesian (includeRight : R →ₐ[K] L ⊗[K] R) z j w) : Function.Injective j := by
  let a : S →ₐ[K] L ⊗[K] S := includeRight
  let b := (extensionMap L z).restrictScalars K
  have hs : a.comp z = b.comp includeRight := AlgHom.ext fun r =>
    (extensionMap_right L z r).symm
  obtain ⟨q,⟨hq,_⟩,_⟩ := h.lift a b hs
  intro x y hxy
  apply extension_injective (K := K) L S
  change a x = a y
  rw [← hq,AlgHom.comp_apply,AlgHom.comp_apply,hxy]

variable {L}

theorem extension_lift_compatible (h : Lifts (extensionMap L f)) (l : L →ₐ[K] T)
    (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    (sq : Cartesian i z j w) {a : A →ₐ[K] R} {b : B →ₐ[K] S} (c : B →ₐ[K] T)
    (ha : c.comp f = i.comp a) (hb : w.comp c = j.comp b) : Compatible i c := by
  intro D _ _ u v huv
  obtain ⟨E,_,_,p,q,hs,hq,hq'⟩ := nil_square (u.comp i) hz hn
  have he (m : T →ₐ[K] D) (hm : u.comp i = m.comp i) :
      q.comp (m.comp c) = p.comp b := by
    obtain ⟨r,⟨hr,hr'⟩,_⟩ := sq.lift p (q.comp m) (by rw [hs.square,hm,AlgHom.comp_assoc])
    rw [← AlgHom.comp_assoc,← hr',AlgHom.comp_assoc,hb,← AlgHom.comp_assoc,hr]
  have hj (m : T →ₐ[K] D) (hm : u.comp i = m.comp i) :
      (m.comp c).comp f = (u.comp i).comp a := by
    rw [AlgHom.comp_assoc,ha,← AlgHom.comp_assoc,← hm]
  have hc : q.comp ((u.comp i).comp a) = (p.comp b).comp f := by
    rw [← hj u rfl,← AlgHom.comp_assoc,he u rfl]
  exact (lifts_over_extension h (u.comp l) hq hq' _ _ hc).unique
    ⟨he u rfl,hj u rfl⟩ ⟨he v huv,hj v huv⟩

end PhaseTwo.Rep
