import PhaseTwo.BranchVanish

/-!
# The finite pushout used to detect the open étale locus

We use the ring pushout, so the structural map on the Frobenius side
need not be linear over the ground field.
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

structure RingPush {R S A T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    (f : R →+* S) (g : R →+* A) (i : A →+* T) (j : S →+* T) : Prop where
  agree : ∀ r, j (f r) = i (g r)
  lift : ∀ {D : Type} [CommRing D] (a : A →+* D) (b : S →+* D),
    (∀ r, b (f r) = a (g r)) → ∃ t : T →+* D,
      (∀ r, t (i r) = a r) ∧ ∀ s, t (j s) = b s
  ext : ∀ {D : Type} [CommRing D] {u v : T →+* D},
    (∀ a, u (i a) = v (i a)) → (∀ s, u (j s) = v (j s)) → u = v

omit [Algebra K R] [Algebra K S] [Algebra K A] in
theorem finite_pushout [IsNoetherianRing S] (f : R →+* S) {g : R →+* A} (hg : g.Finite) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T)
      (i : A →+* T) (j : S →+* T), RingPush f g i j := by
  let := f.toAlgebra
  let := g.toAlgebra
  let : Module.Finite R A := hg
  let T := S ⊗[R] A
  let : IsNoetherianRing T :=
    isNoetherian_of_tower S (inferInstance : IsNoetherian S T)
  let i : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  let j : S →ₐ[R] T := Algebra.TensorProduct.includeLeft
  refine ⟨T,inferInstance,inferInstance,i.toRingHom,j.toRingHom,?_,?_,?_⟩
  · exact fun r => (j.commutes r).trans (i.commutes r).symm
  · intro D _ a b h
    let := (a.comp g).toAlgebra
    let x : S →ₐ[R] D := { b with commutes' := h }
    let y : A →ₐ[R] D := { a with commutes' := fun _ => rfl }
    let t := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
    refine ⟨t.toRingHom,fun r => ?_,fun s => ?_⟩
    · change t (1 ⊗ₜ[R] r) = y r
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    change t (s ⊗ₜ[R] 1) = x s
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  intro D _ u v ha hs
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | tmul s a =>
    have he : s ⊗ₜ[R] a = j.toRingHom s * i.toRingHom a := by
      change _ = (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,map_mul,ha,hs]


end PhaseTwo.Rep
