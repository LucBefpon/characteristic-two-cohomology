import CharTwo.VertexInjPolynomial
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Transporting the self-injective dimension through a ring equivalence

Coinduction along a ring equivalence has a one-element free basis.
The adjunction with its inverse identifies the coinduced module with
the ring, giving the same self-injective bound.
-/

noncomputable section
namespace CharTwo.Vertex

open Injective
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S]

theorem gorenstein_equiv (e : R ≃+* S) (h : Gorenstein S) : Gorenstein R := by
  let := e.symm.toRingHom.toAlgebra
  let L : S →ₗ[S] R := {
    toFun := e.symm
    map_add' := map_add _
    map_smul' := fun c x => by
      change e.symm (c*x) = c • e.symm x
      rw [map_mul,Algebra.smul_def]
      rfl }
  let E : S ≃ₗ[S] R := LinearEquiv.ofBijective L e.symm.bijective
  let b := (Module.Basis.singleton Unit S).map E
  have hb (i : Unit) : b i = 1 := by
    rw [show b = _ from rfl,Module.Basis.map_apply,Module.Basis.singleton_apply]
    exact map_one e.symm
  let j := Coind.adjoint (A := R) E.symm.toLinearMap
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have hw : E.symm ((1 : R)*x) = E.symm ((1 : R)*y) :=
        congrArg (fun f : Coind S R S => f 1) he
      simpa only [one_mul] using E.symm.injective hw
    intro f
    refine ⟨E (f 1),?_⟩
    change (j (E (f 1))).lin = f.lin
    apply b.ext
    intro i
    rw [hb]
    change E.symm ((1 : R)*E (f 1)) = f 1
    rw [one_mul,E.symm_apply_apply]
  obtain ⟨hs,n,hn⟩ := h
  let := Module.Finite.of_basis b
  exact ⟨IsNoetherianRing.of_finite S R,n,Injective.equiv (LinearEquiv.ofBijective j hj)
    (Coind.bound b hn)⟩

end CharTwo.Vertex
