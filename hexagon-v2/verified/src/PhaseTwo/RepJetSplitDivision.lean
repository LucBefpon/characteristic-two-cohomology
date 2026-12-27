import PhaseTwo.RepJetSplitSquare

/-!
# A uniform local denominator for square roots of fractions

Pull the numerator and denominator into the relative Frobenius square.
The same element that clears an inverse also kills its kernel.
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

theorem FrobSquare.division [CharP T 2] [CharP R 2]
    (P : FrobSquare f i j h) {t : T} (ht : InverseAt h t)
    (s : R →+ R) (hs : s 1 = 1) (hl : ∀ x y, s (x^2 * y) = x * s y)
    (a b c : S) (he : a^2 = b^2 * c) :
    ∃ d : S, a * h t = b * d := by
  obtain ⟨e,he₁,he₂⟩ := P.retraction s hs hl
  obtain ⟨x,hx⟩ := ht.onto c
  have hp : e (j (h t)) = h t := by
    simpa only [mul_one,he₁] using he₂ (h t) 1
  have hg : h (j a * t) = h (j b * x) := by
    rw [map_mul,map_mul,P.right,P.right,hx,he]
    ac_rfl
  have hh := congrArg e (ht.eq _ _ hg)
  rw [mul_left_comm t (j a),mul_left_comm t (j b),← sq,P.square,he₂,he₂,hp] at hh
  exact ⟨e (t*x),hh⟩

theorem jet_division [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (s : R →+ R) (hs : s 1 = 1)
    (hl : ∀ x y, s (x^2 * y) = x * s y)
    {u : S →ₐ[K] K} (hf : JetAt f u) :
    ∃ t : S, u t = 1 ∧ ∀ a b c : S, a^2 = b^2 * c → ∃ d : S, a * t = b * d := by
  let := u.toRingHom.domain_nontrivial
  let := f.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  obtain ⟨T,_,_,_,i,j,h,P⟩ := frob_square f
  let := h.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K T) 2 (by decide)
  obtain ⟨t,ht,hi⟩ := P.near hf
  exact ⟨h t,ht,P.division hi s hs hl⟩


end PhaseTwo.Rep
