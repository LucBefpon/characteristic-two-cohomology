import PhaseTwo.RepJetSplitTensor

/-!
# A splitting on the relative Frobenius square
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R S A D T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing D] [CommRing T]
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K R] [Algebra K S] [Algebra K T]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}

theorem FrobSquare.ring_ext (P : FrobSquare f i j h) {a b : T →+* D}
    (hl : ∀ r, a (i r) = b (i r)) (hr : ∀ x, a (j x) = b (j x)) : a = b := by
  let := (a.comp (algebraMap K T)).toAlgebra
  let p : T →ₐ[K] D := { a with commutes' := fun _ => rfl }
  have hq (x : K) : b (algebraMap K T x) = a (algebraMap K T x) := by
    rw [← i.commutes,hl]
  let q : T →ₐ[K] D := { b with commutes' := hq }
  have he := P.ext (u := p) (v := q) hl hr
  exact congrArg AlgHom.toRingHom he

theorem FrobSquare.square [CharP T 2] (P : FrobSquare f i j h) (t : T) : t^2 = j (h t) := by
  have he : frobenius T 2 = j.comp h.toRingHom := by
    apply P.ring_ext
    · intro r
      change i r ^ 2 = j (h (i r))
      rw [P.left,P.agree]
    intro s
    change j s ^ 2 = j (h (j s))
    rw [P.right,map_pow]
  exact DFunLike.congr_fun he t

theorem FrobSquare.retraction [CharP R 2] (P : FrobSquare f i j h)
    (s : R →+ R) (hs : s 1 = 1) (hl : ∀ x y, s (x^2 * y) = x * s y) :
    ∃ e : T → S, e 1 = 1 ∧ ∀ b t, e (j b * t) = b * e t := by
  obtain ⟨L,_,a,b,e,he,he₁,he₂⟩ := tensor_retraction f.toRingHom (frobenius R 2) s hs hl
  let := (a.comp (algebraMap K R)).toAlgebra
  let a' : R →ₐ[K] L := { a with commutes' := fun _ => rfl }
  have hp (r) : b (f r) = (a' r)^2 := (he r).trans (map_pow a r 2)
  obtain ⟨q,_,hq⟩ := P.lift a' b hp
  refine ⟨e ∘ q,by rw [Function.comp_apply,map_one,he₁],fun x t => ?_⟩
  rw [Function.comp_apply,map_mul,hq,he₂]
  rfl


end PhaseTwo.Rep
